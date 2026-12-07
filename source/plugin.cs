using System;
using BepInEx;
using BepInEx.Bootstrap;
using BepInEx.Configuration;
using BepInEx.Logging;
using UnityEngine;
using Reptile;
using System.IO;
using System.Collections.Generic;
using System.Reflection;
using System.Linq;
using HarmonyLib;

namespace BRCDanceWheelPlus
{
    // Dance breakout inputs. Spray and phone only affect IK arm bones.
    public enum BreakoutInput
    {
        None, Move, Jump, Trick, Slide, Boost, SwitchStyle
    }

    [BepInPlugin("com.desdezerotapes.brcdancewheelplus", "BRC Dance Wheel Plus", "1.3.2")]
    [BepInDependency("com.Dragsun.BunchOfEmotes", BepInDependency.DependencyFlags.SoftDependency)]
    public class Plugin : BaseUnityPlugin
    {
        public static Plugin Instance;
        public static ManualLogSource Log;

        // Game layers for player hitboxes and ambient triggers.
        private const int PlayerHitboxLayer = 18;
        private const int AmbientTriggerLayer = 19;

        private string _baseBundlesFolder;
        private Harmony _harmony;

        // Dance Wheel slot order matches DanceAbility.danceNumber (0-5).
        private enum EffectCategory
        {
            TOPROCK,
            POPPING,
            HOUSEDANCE,
            BREAKING,
            HIPHOP,
            LOCKING
        }

        // Dance wheel configs.
        private sealed class DanceSlot
        {
            public EffectCategory Category;
            public int Index;
            public string DisplayName;
            public string VanillaAnimation;
            public string DefaultFolderName;
            public ConfigEntry<string> Animation;
            public ConfigEntry<bool> Enabled;
            public ConfigEntry<string> FolderName;
            public ConfigEntry<float> Delay;
            public ConfigEntry<float> PreDelay;
            public ConfigEntry<float> RotX;
            public ConfigEntry<float> RotY;
            public ConfigEntry<float> RotZ;
            public ConfigEntry<float> PosX;
            public ConfigEntry<float> PosY;
            public ConfigEntry<float> PosZ;
            public ConfigEntry<bool> UseBoneRotation;
            public ConfigEntry<float> PositionLag;
            public ConfigEntry<bool> FreezeParticleKill;
            public ConfigEntry<bool> WorldSpaceSpawning;
        }

        // Keeps world-space visuals detached while routing interaction branches to live player bones.
        private sealed class WorldSpaceHitboxBridge
        {
            public GameObject Holder;
            public Transform TargetParent;
        }

        // Stores trigger colors and durations for direct AmbientManager updates; the player is already
        // inside the trigger at spawn, so the game's enter event does not fire.
        private sealed class AmbientTriggerEntry
        {
            public AmbientTrigger Trigger;
            public Color Light;
            public Color Shadow;
            public float Duration;
            public float RevertDuration;
        }

        private readonly Dictionary<EffectCategory, DanceSlot> _danceSlots =
            new Dictionary<EffectCategory, DanceSlot>();

        private readonly Dictionary<GameObject, EffectCategory> _prefabCategoryMap =
            new Dictionary<GameObject, EffectCategory>();
        private readonly List<GameObject> _activePuppets = new List<GameObject>();
        private readonly Dictionary<GameObject, EffectCategory> _puppetCategoryMap =
            new Dictionary<GameObject, EffectCategory>();
        private readonly Dictionary<GameObject, bool> _puppetStateCache =
            new Dictionary<GameObject, bool>();
        // Remembers which effect session each puppet was last started for, so a new session
        // always restarts the effect even if the puppet never visibly went inactive in between.
        private readonly Dictionary<GameObject, int> _puppetSessionSeen =
            new Dictionary<GameObject, int>();
        private readonly Dictionary<Transform, Transform> _boneMap =
            new Dictionary<Transform, Transform>();
        private readonly Dictionary<Transform, EffectCategory> _boneCategoryMap =
            new Dictionary<Transform, EffectCategory>();
        private readonly List<Transform> _mainCameraFollowers = new List<Transform>();

        // Hitbox puppets parented to the player visual; tracked so they can detach while frozen.
        private readonly HashSet<GameObject> _hitboxPuppets = new HashSet<GameObject>();

        // World-space hitbox/script branches stay on matching player bones; the visual root stays in place.
        private readonly Dictionary<GameObject, List<WorldSpaceHitboxBridge>> _worldSpaceHitboxBridges =
            new Dictionary<GameObject, List<WorldSpaceHitboxBridge>>();

        // AmbientTrigger entries used to apply and restore colors through AmbientManager.
        private readonly Dictionary<GameObject, List<AmbientTriggerEntry>> _ambientTriggerEntries =
            new Dictionary<GameObject, List<AmbientTriggerEntry>>();
        private GameObject _ambientOwner;
        private AmbientTriggerEntry _ambientEntry;
        private AmbientManager _ambientManager;
        private AmbientManager _ambientAppliedManager;
        private bool _ambientApplied;
        private bool _ambientFallbackActive;
        private Color _ambientBackupLight;
        private Color _ambientBackupShadow;
        private float _nextAmbientManagerSearch;
        private bool _ambientOutsideLogged;
        private bool _ambientReflectionResolved;
        private MethodInfo _ambientStartMethod;
        private MethodInfo _ambientRevertMethod;

        private FieldInfo _characterVisualField;

        public ConfigEntry<bool> IsEnabled;
        public ConfigEntry<string> EffectsBundlesLocation;
        public ConfigEntry<bool> StopWithVanillaDanceEnd;
        public ConfigEntry<bool> HideDanceWheelUI;
        public ConfigEntry<bool> BlockLockedCombo;
        public ConfigEntry<bool> BlockShieldBashKnockback;
        public ConfigEntry<bool> ForceAmbientTrigger;

        private string _lastEffectsBundlesLocation = "";
        private readonly Dictionary<EffectCategory, string> _lastFolderNames =
            new Dictionary<EffectCategory, string>();
        private readonly Dictionary<EffectCategory, bool> _lastWorldSpaceSettings =
            new Dictionary<EffectCategory, bool>();

        private bool _needsRefresh = false;
        private Transform _lastVisualRoot = null;
        private float _characterLoadTimeout = 0f;
        private int _lastBoneCount = 0;

        // Tracks the active Dance Wheel slot through its post-release grace period.
        private int _effectSessionSlot = -1;
        private int _effectSessionId = 0;
        private float _effectSessionStartTime;
        private float _effectSessionEndTime;
        private bool _effectSessionEnded;
        private bool _effectSessionEffectStarted;

        public static bool ModEnabled
        {
            get { return Instance != null && Instance.IsEnabled != null && Instance.IsEnabled.Value; }
        }

        public static bool StopEffectsWithVanillaEnd
        {
            get
            {
                return Instance == null || Instance.StopWithVanillaDanceEnd == null || Instance.StopWithVanillaDanceEnd.Value;
            }
        }

        public static bool HideDanceWheelUIEnabled
        {
            get
            {
                return Instance != null && Instance.HideDanceWheelUI != null && Instance.HideDanceWheelUI.Value;
            }
        }

        public static bool BlockLockedComboEnabled
        {
            get
            {
                return Instance != null && Instance.BlockLockedCombo != null && Instance.BlockLockedCombo.Value;
            }
        }

        public static bool BlockShieldBashKnockbackEnabled
        {
            get
            {
                return Instance != null && Instance.BlockShieldBashKnockback != null && Instance.BlockShieldBashKnockback.Value;
            }
        }

        public static bool ForceAmbientTriggerEnabled
        {
            get
            {
                return Instance != null && Instance.ForceAmbientTrigger != null && Instance.ForceAmbientTrigger.Value;
            }
        }

        private static DanceSlot GetSlot(int danceNumber)
        {
            if (Instance == null || danceNumber < 0 || danceNumber > 5)
                return null;

            DanceSlot slot;
            return Instance._danceSlots.TryGetValue((EffectCategory)danceNumber, out slot) ? slot : null;
        }

        public static string GetSlotAnimation(int danceNumber)
        {
            DanceSlot slot = GetSlot(danceNumber);
            return slot != null ? slot.Animation.Value : null;
        }

        // A slot requires an existing selected folder.
        public static bool IsSlotEffectEnabled(int danceNumber)
        {
            DanceSlot slot = GetSlot(danceNumber);
            return slot != null && slot.Enabled.Value && Instance.IsSlotFolderAvailable(slot);
        }

        public static int ResolveAnimationHash(string animString)
        {
            if (string.IsNullOrWhiteSpace(animString))
                return Animator.StringToHash("idle");

            animString = animString.Trim();
            if (BunchOfEmotesSupport.Installed)
            {
                int boeGameAnim;
                if (BunchOfEmotesSupport.TryGetGameAnimationForCustomAnimation(animString, out boeGameAnim))
                    return boeGameAnim;
            }

            int hash = Animator.StringToHash(animString);
            if (hash != 0) return hash;
            return Animator.StringToHash(animString.ToLowerInvariant());
        }

        public static bool IsCustomDanceAnimation(int danceNumber)
        {
            DanceSlot slot = GetSlot(danceNumber);
            if (slot == null) return false;
            return IsCustomAnimation(slot.Animation.Value, slot.VanillaAnimation);
        }

        private static bool IsCustomAnimation(string configuredAnimation, string vanillaAnimation)
        {
            if (string.IsNullOrWhiteSpace(configuredAnimation))
                return false;
            return ResolveAnimationHash(configuredAnimation) != Animator.StringToHash(vanillaAnimation);
        }

        private void Awake()
        {
            Instance = this;
            Log = Logger;

            IsEnabled = Config.Bind(
                "1. General",
                "Enabled",
                true,
                "Turns BRC Dance Wheel Plus on or off.");

            EffectsBundlesLocation = Config.Bind(
                "1. General",
                "Effects Bundles Path",
                Path.Combine(Paths.BepInExRootPath, "EffectsBundles"),
                "Folder where your dance effect bundle files (.cbb) are stored.");

            StopWithVanillaDanceEnd = Config.Bind(
                "1. General",
                "Stop Effects With Vanilla Dance End",
                true,
                "Controls whether effects for the game's original dance animations stop automatically or remain active until you interrupt the dance.");

            HideDanceWheelUI = Config.Bind(
                "1. General",
                "Hide Dance Wheel UI",
                false,
                "Hides the visual Dance Wheel UI while still allowing you to select dances.");

            BlockLockedCombo = Config.Bind(
                "1. General",
                "Block Locked Combo",
                false,
                "Blocks native hit-bounce and SprayEnemiesAbility activation so custom player hitboxes do not snap or teleport the player into locked-combo animations.");

            BlockShieldBashKnockback = Config.Bind(
                "1. General",
                "Block Shield Bash Knockback",
                false,
                "Blocks SHIELDBASH knockback activation and its start routine so custom player hitboxes do not trigger the shield-bash knockback or stun animation.");

            ForceAmbientTrigger = Config.Bind(
                "1. General",
                "Force Ambient Trigger",
                true,
                "Applies AmbientTrigger colors directly through the game's AmbientManager while the effect is active and the player is inside the trigger. Needed because the player is already inside the trigger when the effect spawns, so the game never sees an 'enter' event. The ambient is reverted when the effect ends. It also follows the trigger in the Unity hierarchy: if an animation deactivates the AmbientTrigger object (or a parent), disables its component or colliders, or moves it away from the player, the ambient is reverted right away and applied again when it returns.");

            _danceSlots.Add(EffectCategory.TOPROCK, CreateDanceSlot(2, EffectCategory.TOPROCK, "TOPROCK", "toprock", "Slot 1 (Top Rock)"));
            _danceSlots.Add(EffectCategory.POPPING, CreateDanceSlot(3, EffectCategory.POPPING, "POPPING", "popping", "Slot 2 (Popping)"));
            _danceSlots.Add(EffectCategory.HOUSEDANCE, CreateDanceSlot(4, EffectCategory.HOUSEDANCE, "HOUSEDANCE", "housedance", "Slot 3 (House Dance)"));
            _danceSlots.Add(EffectCategory.BREAKING, CreateDanceSlot(5, EffectCategory.BREAKING, "BREAKING", "breaking", "Slot 4 (Breaking)"));
            _danceSlots.Add(EffectCategory.HIPHOP, CreateDanceSlot(6, EffectCategory.HIPHOP, "HIPHOP", "hiphop", "Slot 5 (Hip Hop)"));
            _danceSlots.Add(EffectCategory.LOCKING, CreateDanceSlot(7, EffectCategory.LOCKING, "LOCKING", "locking", "Slot 6 (Locking)"));

            IsEnabled.SettingChanged += (sender, args) =>
            {
                if (IsEnabled.Value)
                    _needsRefresh = true;
                else
                    DanceWheelUIVisibility.Restore();
            };

            // Bring the Dance Wheel UI back as soon as the hide setting is turned off.
            HideDanceWheelUI.SettingChanged += (sender, args) =>
            {
                if (!HideDanceWheelUI.Value)
                    DanceWheelUIVisibility.Restore();
            };

            _baseBundlesFolder = EffectsBundlesLocation.Value;
            EnsureDirectoryExists(_baseBundlesFolder);
            EnsureDefaultDanceFoldersExist();
            RegisterSlotSettingHandlers();
            ValidateConfiguredSlots();

            BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;
            _characterVisualField = typeof(Player).GetField("characterVisual", flags);

            BunchOfEmotesSupport.Initialize();

            _harmony = new Harmony("com.desdezerotapes.brcdancewheelplus");
            _harmony.PatchAll();

            RefreshEffects();
            StoreFolderAndWorldSpaceSnapshots();
            _needsRefresh = true;

            Logger.LogInfo("BRC Dance Wheel Plus v1.3.2 initialized (Player Hitbox + AmbientTrigger bridges enabled). Active bundle path: " + _baseBundlesFolder);
        }

        private DanceSlot CreateDanceSlot(int order, EffectCategory category, string danceName, string vanillaAnimation, string slotLabel)
        {
            string section = order + ". " + danceName;

            return new DanceSlot
            {
                Category = category,
                Index = order - 2,
                DisplayName = danceName,
                VanillaAnimation = vanillaAnimation,
                DefaultFolderName = danceName,
                Animation = Config.Bind(section, danceName + " Animation", vanillaAnimation,
                    "Animation or Bunch of Emotes emote used for " + slotLabel + ". Leave the default to use the game's original animation."),
                Enabled = Config.Bind(section, "Enable " + danceName, false,
                    "Turns on effects from the selected folder while using this Dance Wheel dance."),
                FolderName = Config.Bind(section, danceName + " Folder", danceName,
                    "Name of an existing folder inside Effects Bundles that contains this dance's .cbb effect files. Only the six default folders are created automatically."),
                Delay = Config.Bind(section, danceName + " Delay", 0f,
                    "How many seconds the effect stays active after you stop this dance."),
                PreDelay = Config.Bind(section, danceName + " Pre Delay", 0f,
                    "How many seconds to wait after starting this dance before the effect turns on."),
                RotX = Config.Bind(section, "Rotation X", 0f, "Rotate this dance effect around its X axis."),
                RotY = Config.Bind(section, "Rotation Y", 0f, "Rotate this dance effect around its Y axis."),
                RotZ = Config.Bind(section, "Rotation Z", 0f, "Rotate this dance effect around its Z axis."),
                PosX = Config.Bind(section, "Position X", 0f, "Move this dance effect left or right."),
                PosY = Config.Bind(section, "Position Y", 0f, "Move this dance effect up or down."),
                PosZ = Config.Bind(section, "Position Z", 0f, "Move this dance effect forward or backward."),
                UseBoneRotation = Config.Bind(section, "Use Bone Rotation", true,
                    "Match the effect's rotation to the character part it is attached to. Turn off to keep it upright relative to the character's facing direction."),
                PositionLag = Config.Bind(section, "Position Lag", 0f,
                    "Smooth the effect's movement as it follows the player or attached character part. 0 = no smoothing."),
                FreezeParticleKill = Config.Bind(section, "Freeze Particle Kill", true,
                    "Keep the effect in place after it turns off so particles already emitted can finish playing."),
                WorldSpaceSpawning = Config.Bind(section, "World Space Spawning", false,
                    "Spawn the visual effect at the player's location without making its visual root follow afterward. Recognized player hitbox/script branches remain attached to matching live player bones.")
            };
        }

        private void RegisterSlotSettingHandlers()
        {
            foreach (DanceSlot slot in _danceSlots.Values)
            {
                DanceSlot captured = slot;
                captured.Enabled.SettingChanged += (sender, args) =>
                {
                    if (captured.Enabled.Value && !IsSlotFolderAvailable(captured))
                    {
                        captured.Enabled.Value = false;
                        Logger.LogWarning("[BRC] " + captured.DisplayName + " was not enabled because its configured folder does not exist: '" + captured.FolderName.Value + "'.");
                    }
                    _needsRefresh = true;
                };

                captured.FolderName.SettingChanged += (sender, args) =>
                {
                    if (captured.Enabled.Value && !IsSlotFolderAvailable(captured))
                    {
                        captured.Enabled.Value = false;
                        Logger.LogWarning("[BRC] " + captured.DisplayName + " was disabled because its configured folder does not exist: '" + captured.FolderName.Value + "'.");
                    }
                    _needsRefresh = true;
                };
            }
        }

        private void ValidateConfiguredSlots()
        {
            foreach (DanceSlot slot in _danceSlots.Values)
            {
                if (slot.Enabled.Value && !IsSlotFolderAvailable(slot))
                {
                    slot.Enabled.Value = false;
                    Logger.LogWarning("[BRC] " + slot.DisplayName + " was disabled because its configured folder does not exist: '" + slot.FolderName.Value + "'. No folder was created.");
                }
            }
        }

        private void EnsureDirectoryExists(string path)
        {
            if (!string.IsNullOrEmpty(path) && !Directory.Exists(path))
                Directory.CreateDirectory(path);
        }

        // Create only the six default folders; custom folders must already exist.
        private void EnsureDefaultDanceFoldersExist()
        {
            if (string.IsNullOrWhiteSpace(_baseBundlesFolder))
                return;

            EnsureDirectoryExists(_baseBundlesFolder);
            foreach (DanceSlot slot in _danceSlots.Values)
            {
                if (!IsSafeFolderName(slot.DefaultFolderName))
                    continue;

                string defaultPath = Path.Combine(_baseBundlesFolder, slot.DefaultFolderName);
                EnsureDirectoryExists(defaultPath);
            }
        }

        private bool IsSafeFolderName(string folderName)
        {
            if (string.IsNullOrWhiteSpace(folderName))
                return false;

            string name = folderName.Trim();
            if (name == "." || name == ".." || Path.IsPathRooted(name))
                return false;
            if (name.IndexOf('/') >= 0 || name.IndexOf('\\') >= 0)
                return false;
            if (name.IndexOfAny(Path.GetInvalidFileNameChars()) >= 0)
                return false;

            return true;
        }

        private bool IsSlotFolderAvailable(DanceSlot slot)
        {
            string unused;
            return TryGetExistingSlotFolderPath(slot, out unused);
        }

        private bool TryGetExistingSlotFolderPath(DanceSlot slot, out string folderPath)
        {
            folderPath = null;
            if (slot == null || string.IsNullOrWhiteSpace(_baseBundlesFolder))
                return false;

            string folderName = slot.FolderName != null ? slot.FolderName.Value : null;
            if (!IsSafeFolderName(folderName))
                return false;

            try
            {
                string root = Path.GetFullPath(_baseBundlesFolder);
                string candidate = Path.GetFullPath(Path.Combine(root, folderName.Trim()));
                string rootPrefix = root.TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar)
                    + Path.DirectorySeparatorChar;

                if (!candidate.StartsWith(rootPrefix, StringComparison.OrdinalIgnoreCase))
                    return false;
                if (!Directory.Exists(candidate))
                    return false;

                folderPath = candidate;
                return true;
            }
            catch (Exception ex)
            {
                Logger.LogWarning("[BRC] Invalid folder path for " + slot.DisplayName + ": " + ex.Message);
                return false;
            }
        }

        private void OnEnable()
        {
            Application.onBeforeRender += OnBeforeRender;
        }

        [HarmonyPatch(typeof(Player), "SetCharacter")]
        public static class PlayerSetCharacterPatch
        {
            [HarmonyPostfix]
            public static void Postfix(Player __instance)
            {
                if (Traverse.Create(__instance).Field("isAI").GetValue<bool>())
                    return;
                if (Instance == null)
                    return;

                DanceHold.Release("character changed");
                Instance._needsRefresh = true;
                Instance._characterLoadTimeout = 3.5f;
                Instance.Logger.LogInfo("[BRC] Character changed. Refreshing and monitoring delayed bone loads...");
            }
        }

        private void RefreshEffects()
        {
            _baseBundlesFolder = EffectsBundlesLocation.Value;
            EnsureDirectoryExists(_baseBundlesFolder);
            EnsureDefaultDanceFoldersExist();
            _prefabCategoryMap.Clear();

            // Skip missing or invalid folders.
            foreach (DanceSlot slot in _danceSlots.Values)
            {
                string existingFolder;
                if (!TryGetExistingSlotFolderPath(slot, out existingFolder))
                {
                    if (slot.Enabled.Value)
                    {
                        slot.Enabled.Value = false;
                        Logger.LogWarning("[BRC] " + slot.DisplayName + " was disabled because its configured folder is missing or invalid: '" + slot.FolderName.Value + "'.");
                    }
                    continue;
                }

                LoadBundlesFromFolder(existingFolder, slot.Category);
            }

            StoreFolderAndWorldSpaceSnapshots();
        }

        private void StoreFolderAndWorldSpaceSnapshots()
        {
            _lastEffectsBundlesLocation = EffectsBundlesLocation.Value;
            _lastFolderNames.Clear();
            _lastWorldSpaceSettings.Clear();

            foreach (DanceSlot slot in _danceSlots.Values)
            {
                _lastFolderNames[slot.Category] = slot.FolderName.Value;
                _lastWorldSpaceSettings[slot.Category] = slot.WorldSpaceSpawning.Value;
            }
        }

        private bool FolderOrWorldSpaceSettingsChanged()
        {
            if (EffectsBundlesLocation.Value != _lastEffectsBundlesLocation)
                return true;

            foreach (DanceSlot slot in _danceSlots.Values)
            {
                if (!_lastFolderNames.ContainsKey(slot.Category) ||
                    slot.FolderName.Value != _lastFolderNames[slot.Category])
                    return true;

                if (!_lastWorldSpaceSettings.ContainsKey(slot.Category) ||
                    slot.WorldSpaceSpawning.Value != _lastWorldSpaceSettings[slot.Category])
                    return true;
            }

            return false;
        }

        private void LoadBundlesFromFolder(string targetPath, EffectCategory category)
        {
            if (string.IsNullOrWhiteSpace(targetPath) || !Directory.Exists(targetPath))
                return;

            foreach (string file in Directory.GetFiles(targetPath, "*.cbb", SearchOption.TopDirectoryOnly))
            {
                AssetBundle bundle = AssetBundle.LoadFromFile(file);
                if (bundle == null)
                {
                    Logger.LogWarning("[BRC] Could not load asset bundle: " + file);
                    continue;
                }

                try
                {
                    GameObject[] assets = bundle.LoadAllAssets<GameObject>();
                    foreach (GameObject prefab in assets)
                    {
                        if (prefab != null && !_prefabCategoryMap.ContainsKey(prefab))
                            _prefabCategoryMap.Add(prefab, category);
                    }
                }
                finally
                {
                    bundle.Unload(false);
                }
            }
        }

        // Starts a Dance Wheel effect session.
        public void BeginEffectSession(int danceNumber)
        {
            if (danceNumber < 0 || danceNumber > 5)
                return;

            _effectSessionSlot = danceNumber;
            _effectSessionId++;
            _effectSessionStartTime = Time.time;
            _effectSessionEndTime = 0f;
            _effectSessionEnded = false;
            _effectSessionEffectStarted = false;
        }

        // Ends a Dance Wheel effect session when the dance is released.
        public void EndEffectSession(int danceNumber)
        {
            if (_effectSessionSlot != danceNumber || _effectSessionEnded)
                return;

            DanceSlot slot = GetSlot(danceNumber);
            if (ModEnabled && slot != null && slot.Enabled.Value && IsSlotFolderAvailable(slot))
            {
                float preDelay = GetNonNegativeSeconds(slot.PreDelay);
                if (Time.time - _effectSessionStartTime >= preDelay)
                    _effectSessionEffectStarted = true;
            }

            _effectSessionEndTime = Time.time;
            _effectSessionEnded = true;
        }

        private static float GetNonNegativeSeconds(ConfigEntry<float> setting)
        {
            if (setting == null)
                return 0f;

            float value = setting.Value;
            if (float.IsNaN(value) || float.IsInfinity(value))
                return 0f;
            return Mathf.Max(0f, value);
        }

        private bool IsSlotEffectActive(EffectCategory category)
        {
            DanceSlot slot;
            if (!_danceSlots.TryGetValue(category, out slot) || !slot.Enabled.Value)
                return false;
            if (!IsSlotFolderAvailable(slot))
                return false;
            if (_effectSessionSlot != (int)category)
                return false;

            if (!_effectSessionEnded)
            {
                float preDelay = GetNonNegativeSeconds(slot.PreDelay);
                if (Time.time - _effectSessionStartTime < preDelay)
                    return false;

                _effectSessionEffectStarted = true;
                return true;
            }

            if (!_effectSessionEffectStarted)
                return false;

            float delay = GetNonNegativeSeconds(slot.Delay);
            return Time.time - _effectSessionEndTime < delay;
        }

        private void LateUpdate()
        {
            DanceHold.Tick();

            Player player = WorldHandler.instance != null ? WorldHandler.instance.GetCurrentPlayer() : null;
            if (player == null)
                return;

            object visualObj = _characterVisualField != null ? _characterVisualField.GetValue(player) : null;
            if (visualObj == null)
                return;

            Transform visualRoot = ExtractTransform(visualObj);
            if (visualRoot == null)
                return;

            if (visualRoot != _lastVisualRoot)
            {
                _lastVisualRoot = visualRoot;
                _needsRefresh = true;
                _characterLoadTimeout = 3.5f;
                Logger.LogInfo("[BRC] Visual root initialized/changed. Monitoring delayed bone loading...");
            }

            if (_characterLoadTimeout > 0f)
            {
                _characterLoadTimeout -= Time.deltaTime;
                // Ignore hitbox puppets parented to the visual when counting character bones.
                int currentBoneCount = CountBones(visualRoot);
                if (currentBoneCount != _lastBoneCount && currentBoneCount > 0)
                {
                    _lastBoneCount = currentBoneCount;
                    _needsRefresh = true;
                    Logger.LogInfo("[BRC] Skeleton structure updated (Bone count: " + currentBoneCount + "). Re-mapping effect attachments...");
                }
            }

            // Rebuild if an active puppet is destroyed externally.
            if (IsEnabled.Value)
            {
                for (int i = 0; i < _activePuppets.Count; i++)
                {
                    if (_activePuppets[i] == null)
                    {
                        _needsRefresh = true;
                        Logger.LogInfo("[BRC] Orphaned/destroyed puppet detected. Forcing refresh.");
                        break;
                    }
                }
            }

            bool settingsRequireRebuild = FolderOrWorldSpaceSettingsChanged();
            if (IsEnabled.Value && (settingsRequireRebuild || _needsRefresh))
            {
                bool reloadBundles = settingsRequireRebuild;
                _needsRefresh = false;
                DestroyPuppets();
                if (reloadBundles)
                    RefreshEffects();
                SpawnPuppets(visualRoot);
            }
            else if (!IsEnabled.Value && _activePuppets.Count > 0)
            {
                DestroyPuppets();
            }

            UpdatePuppetLogic(player, visualRoot);
        }

        // Counts character transforms, excluding puppet subtrees.
        private int CountBones(Transform root)
        {
            if (root == null)
                return 0;

            int count = 1;
            foreach (Transform child in root)
            {
                if (child.name.IndexOf("puppet", StringComparison.OrdinalIgnoreCase) >= 0)
                    continue;
                count += CountBones(child);
            }
            return count;
        }

        // Finds the owning puppet, including hitbox puppets parented to the player visual.
        private GameObject GetPuppetRoot(Transform part)
        {
            Transform current = part;
            while (current != null)
            {
                if (_puppetCategoryMap.ContainsKey(current.gameObject))
                    return current.gameObject;
                current = current.parent;
            }
            return null;
        }

        // Player Hitbox Bridge
        // Named hitboxes and colliders already on layer 18 are set to layer 18 and triggers.
        // Existing collider shapes and settings are preserved.
        private static bool IsHitboxCollider(Collider col)
        {
            if (col == null)
                return false;
            return col.name.IndexOf("Hitbox", StringComparison.OrdinalIgnoreCase) >= 0
                || col.gameObject.layer == PlayerHitboxLayer;
        }

        // Also recognizes PlayerHitbox scripts when the object is not named "Hitbox".
        private static bool HasPlayerHitboxScript(GameObject target)
        {
            if (target == null)
                return false;

            Component[] components = target.GetComponents<Component>();
            for (int i = 0; i < components.Length; i++)
            {
                Component component = components[i];
                if (component == null || component is Transform)
                    continue;

                if (component.GetType().Name.IndexOf("PlayerHitbox", StringComparison.OrdinalIgnoreCase) >= 0)
                    return true;
            }

            return false;
        }

        private int RegisterPlayerHitboxes(GameObject puppet)
        {
            HashSet<GameObject> registeredObjects = new HashSet<GameObject>();

            foreach (Collider col in puppet.GetComponentsInChildren<Collider>(true))
            {
                if (!IsHitboxCollider(col))
                    continue;

                col.gameObject.layer = PlayerHitboxLayer;
                col.isTrigger = true;
                registeredObjects.Add(col.gameObject);
            }

            // Also register objects with a PlayerHitbox script.
            foreach (Transform child in puppet.GetComponentsInChildren<Transform>(true))
            {
                if (child == null || !HasPlayerHitboxScript(child.gameObject))
                    continue;

                registeredObjects.Add(child.gameObject);

                // Apply the same layer and trigger settings to colliders on script-marked objects.
                foreach (Collider scriptCollider in child.GetComponentsInChildren<Collider>(true))
                {
                    if (scriptCollider == null)
                        continue;

                    scriptCollider.gameObject.layer = PlayerHitboxLayer;
                    scriptCollider.isTrigger = true;
                }
            }

            return registeredObjects.Count;
        }

        // In world-space mode, move interaction branches to matching player bones and leave the
        // visual root in place. Branches without a match fall back to playerVisual.
        private void AttachWorldSpaceHitboxBranches(GameObject puppet, Transform playerVisual, EffectCategory category)
        {
            if (puppet == null || playerVisual == null || _worldSpaceHitboxBridges.ContainsKey(puppet))
                return;

            Transform puppetRoot = puppet.transform;
            HashSet<Transform> interactionTransforms = new HashSet<Transform>();

            foreach (Collider col in puppet.GetComponentsInChildren<Collider>(true))
            {
                if (IsHitboxCollider(col))
                    interactionTransforms.Add(col.transform);
            }

            foreach (Transform child in puppet.GetComponentsInChildren<Transform>(true))
            {
                if (child != null && HasPlayerHitboxScript(child.gameObject))
                    interactionTransforms.Add(child);
            }

            Dictionary<Transform, Transform> branchTargets = new Dictionary<Transform, Transform>();

            foreach (Transform interactionTransform in interactionTransforms)
            {
                if (interactionTransform == null)
                    continue;

                Transform matchedPuppetBone = null;
                Transform matchedPlayerBone = null;

                // Find the nearest matching player bone, starting at the interaction object so colliders
                // placed directly on bones such as leg2l / leg2r are also supported.
                Transform search = interactionTransform;
                while (search != null && search != puppetRoot)
                {
                    Transform match = FindBone(playerVisual, search.name);
                    if (match != null)
                    {
                        matchedPuppetBone = search;
                        matchedPlayerBone = match;
                        break;
                    }

                    search = search.parent;
                }

                Transform branchRoot;
                Transform targetParent;

                if (matchedPuppetBone != null)
                {
                    if (interactionTransform == matchedPuppetBone)
                    {
                        branchRoot = matchedPuppetBone;
                    }
                    else
                    {
                        // Detach only the interaction branch, leaving sibling visuals on the bone.
                        branchRoot = interactionTransform;
                        while (branchRoot.parent != matchedPuppetBone && branchRoot.parent != null)
                            branchRoot = branchRoot.parent;
                    }

                    targetParent = matchedPlayerBone;
                }
                else
                {
                    // If no bone matches, move the smallest containing branch under playerVisual.
                    branchRoot = interactionTransform;
                    while (branchRoot.parent != puppetRoot && branchRoot.parent != null)
                        branchRoot = branchRoot.parent;

                    targetParent = playerVisual;
                }

                if (branchRoot == null || branchRoot == puppetRoot || targetParent == null)
                {
                    Logger.LogWarning("[BRC] [Hitbox Bridge] A hitbox/script is attached directly to the world-space effect root and cannot be separated from the visual root. Put it on a child GameObject to keep it active while the visual stays behind.");
                    continue;
                }

                if (!branchRoot.IsChildOf(puppetRoot))
                    continue;

                if (!branchTargets.ContainsKey(branchRoot))
                    branchTargets.Add(branchRoot, targetParent);
            }

            List<WorldSpaceHitboxBridge> bridges = new List<WorldSpaceHitboxBridge>();
            int bridgeIndex = 0;

            // Move deepest branches first so nested hitboxes remain available for their own bone attachments.
            List<KeyValuePair<Transform, Transform>> orderedBranches = branchTargets.ToList();
            orderedBranches.Sort((a, b) =>
                GetTransformDepth(b.Key, puppetRoot).CompareTo(GetTransformDepth(a.Key, puppetRoot)));

            foreach (KeyValuePair<Transform, Transform> branchTarget in orderedBranches)
            {
                Transform branchRoot = branchTarget.Key;
                Transform targetParent = branchTarget.Value;

                if (branchRoot == null || targetParent == null || !branchRoot.IsChildOf(puppetRoot))
                    continue;

                // "Puppet" keeps these holders excluded from CountBones and FindBone.
                GameObject holder = new GameObject(
                    "BRC_WorldSpaceHitboxPuppetBridge_" + category + "_" + bridgeIndex++);
                holder.transform.SetParent(targetParent, false);
                holder.transform.localPosition = Vector3.zero;
                holder.transform.localRotation = Quaternion.identity;
                holder.transform.localScale = Vector3.one;

                // Preserve the pose from PlaceWorldSpacePuppet while attaching the branch to its live bone.
                branchRoot.SetParent(holder.transform, true);

                bridges.Add(new WorldSpaceHitboxBridge
                {
                    Holder = holder,
                    TargetParent = targetParent
                });
            }

            _worldSpaceHitboxBridges[puppet] = bridges;

            if (bridges.Count > 0)
            {
                Logger.LogInfo("[BRC] [Hitbox Bridge] Attached " + bridges.Count +
                    " world-space hitbox/script branch(es) for '" + puppet.name +
                    "' to matching live player bones. The visual puppet remains in world space.");
            }
        }

        private static int GetTransformDepth(Transform child, Transform root)
        {
            int depth = 0;
            Transform current = child;
            while (current != null && current != root)
            {
                depth++;
                current = current.parent;
            }

            return current == root ? depth : -1;
        }

        // Active world-space hitbox branches follow player bones. When frozen, holders detach with
        // worldPositionStays; reactivation restores their original parent and local transform.
        private void SyncWorldSpaceHitboxBranches(GameObject puppet, DanceSlot slot, bool shouldBeActive)
        {
            if (puppet == null || slot == null)
                return;

            List<WorldSpaceHitboxBridge> bridges;
            if (!_worldSpaceHitboxBridges.TryGetValue(puppet, out bridges))
                return;

            bool freezeInPlace = !shouldBeActive && slot.FreezeParticleKill.Value;

            foreach (WorldSpaceHitboxBridge bridge in bridges)
            {
                if (bridge == null || bridge.Holder == null)
                    continue;

                Transform holderTransform = bridge.Holder.transform;
                if (freezeInPlace)
                {
                    if (holderTransform.parent != null)
                        holderTransform.SetParent(null, true);
                }
                else if (bridge.TargetParent != null && holderTransform.parent != bridge.TargetParent)
                {
                    holderTransform.SetParent(bridge.TargetParent, false);
                    holderTransform.localPosition = Vector3.zero;
                    holderTransform.localRotation = Quaternion.identity;
                    holderTransform.localScale = Vector3.one;
                }

                // Match particle, audio, renderer and collider states to the main puppet.
                UpdateEffectState(bridge.Holder, shouldBeActive);
            }
        }

        // Keep non-world-space hitbox puppets attached while active; release them when frozen.
        private void SyncHitboxParent(GameObject puppet, DanceSlot slot, bool shouldBeActive, Transform playerVisual)
        {
            if (puppet == null || playerVisual == null || slot == null)
                return;
            if (!_hitboxPuppets.Contains(puppet) || slot.WorldSpaceSpawning.Value)
                return;

            Transform currentParent = puppet.transform.parent;
            if (!shouldBeActive && slot.FreezeParticleKill.Value)
            {
                if (currentParent != null)
                    puppet.transform.SetParent(null, true);
                return;
            }

            if (currentParent != playerVisual)
                puppet.transform.SetParent(playerVisual, true);
        }

        // AmbientTrigger Bridge
        // "AmbientTrigger..." objects use layer 19, a trigger collider and Reptile.AmbientTrigger.
        // Names use "AmbientTrigger #LIGHT,#SHADOW" (no space after the comma); invalid colors
        // default to white / black. Effects spawn with the player already inside, so colors are
        // applied directly through AmbientManager. IsTriggerLive tracks later hierarchy and
        // component changes, while the collider check detects disabled or moved trigger volumes.
        private int InjectAmbientTriggers(GameObject root)
        {
            int injected = 0;
            Transform[] allTransforms = root.GetComponentsInChildren<Transform>(true);
            foreach (Transform t in allTransforms)
            {
                if (t == null || !t.name.StartsWith("AmbientTrigger", StringComparison.OrdinalIgnoreCase))
                    continue;

                try
                {
                    t.gameObject.layer = AmbientTriggerLayer;

                    Collider col = t.GetComponent<Collider>();
                    if (col == null)
                        col = t.gameObject.AddComponent<BoxCollider>();
                    col.isTrigger = true;

                    AmbientTrigger at = t.gameObject.GetComponent<AmbientTrigger>();
                    if (at == null)
                        at = t.gameObject.AddComponent<AmbientTrigger>();

                    Color lightColor = Color.white;
                    Color shadowColor = Color.black;

                    string hexPart = t.name.Substring("AmbientTrigger".Length).Trim();
                    hexPart = hexPart.Split(' ')[0].Split('(')[0];

                    if (!string.IsNullOrEmpty(hexPart) && hexPart.Contains(","))
                    {
                        string[] hexes = hexPart.Split(',');
                        if (hexes.Length >= 2)
                        {
                            string hexLight = hexes[0].Trim();
                            string hexShadow = hexes[1].Trim();

                            if (!hexLight.StartsWith("#")) hexLight = "#" + hexLight;
                            if (!hexShadow.StartsWith("#")) hexShadow = "#" + hexShadow;

                            Color parsedLight;
                            if (ColorUtility.TryParseHtmlString(hexLight, out parsedLight))
                                lightColor = parsedLight;

                            Color parsedShadow;
                            if (ColorUtility.TryParseHtmlString(hexShadow, out parsedShadow))
                                shadowColor = parsedShadow;
                        }
                    }

                    at.AmbientEnvLight = lightColor;
                    at.AmbientEnvShadow = shadowColor;
                    at.transitionDuration = 1.3f;
                    at.revertTransitionDuration = 1.3f;

                    // Store the trigger for direct ambient updates.
                    List<AmbientTriggerEntry> entries;
                    if (!_ambientTriggerEntries.TryGetValue(root, out entries))
                    {
                        entries = new List<AmbientTriggerEntry>();
                        _ambientTriggerEntries[root] = entries;
                    }
                    entries.Add(new AmbientTriggerEntry
                    {
                        Trigger = at,
                        Light = lightColor,
                        Shadow = shadowColor,
                        Duration = at.transitionDuration,
                        RevertDuration = at.revertTransitionDuration
                    });

                    injected++;
                    Logger.LogInfo("[BRC] [AmbientTrigger Bridge] Injected AmbientTrigger on " + t.name + ". Light: " + lightColor + ", Shadow: " + shadowColor);
                }
                catch (Exception ex)
                {
                    Logger.LogWarning("[BRC] [AmbientTrigger Bridge] Could not set up '" + t.name + "': " + ex.Message);
                }
            }
            return injected;
        }

        // Cache AmbientManager reflection methods once; if StartAmbientTransition is unavailable,
        // fall back to its public AmbientEnvLight / AmbientEnvShadow fields.
        private void ResolveAmbientReflection()
        {
            if (_ambientReflectionResolved)
                return;
            _ambientReflectionResolved = true;

            try
            {
                _ambientStartMethod = AccessTools.Method(typeof(AmbientManager), "StartAmbientTransition",
                    new Type[] { typeof(Color), typeof(Color), typeof(float), typeof(AmbientTrigger) });
            }
            catch (Exception ex)
            {
                Logger.LogWarning("[BRC] [AmbientTrigger Bridge] Could not resolve AmbientManager.StartAmbientTransition: " + ex.Message);
            }

            try
            {
                _ambientRevertMethod = AccessTools.Method(typeof(AmbientManager), "RevertAmbient",
                    new Type[] { typeof(float) });
            }
            catch (Exception ex)
            {
                Logger.LogWarning("[BRC] [AmbientTrigger Bridge] Could not resolve AmbientManager.RevertAmbient: " + ex.Message);
            }

            Logger.LogInfo("[BRC] [AmbientTrigger Bridge] AmbientManager hooks: StartAmbientTransition=" +
                (_ambientStartMethod != null ? "found" : "missing (color fallback)") +
                ", RevertAmbient=" + (_ambientRevertMethod != null ? "found" : "missing") + ".");
        }

        // Finds the stage AmbientManager, retrying at intervals instead of every frame.
        private AmbientManager GetAmbientManager()
        {
            if (_ambientManager != null)
                return _ambientManager;

            if (Time.unscaledTime < _nextAmbientManagerSearch)
                return null;
            _nextAmbientManagerSearch = Time.unscaledTime + 1f;

            _ambientManager = FindObjectOfType<AmbientManager>();
            return _ambientManager;
        }

        // Uses transform math because collider bounds and ClosestPoint may be stale on the frame
        // a collider is moved or enabled.
        private static bool ColliderContainsPoint(Collider col, Vector3 worldPoint)
        {
            if (col == null)
                return false;

            BoxCollider box = col as BoxCollider;
            if (box != null)
            {
                Vector3 local = box.transform.InverseTransformPoint(worldPoint) - box.center;
                Vector3 half = box.size * 0.5f;
                return Mathf.Abs(local.x) <= half.x && Mathf.Abs(local.y) <= half.y && Mathf.Abs(local.z) <= half.z;
            }

            SphereCollider sphere = col as SphereCollider;
            if (sphere != null)
            {
                Vector3 local = box_free_LocalPoint(sphere.transform, worldPoint) - sphere.center;
                return local.magnitude <= sphere.radius;
            }

            CapsuleCollider capsule = col as CapsuleCollider;
            if (capsule != null)
            {
                Vector3 local = box_free_LocalPoint(capsule.transform, worldPoint) - capsule.center;
                int axis = Mathf.Clamp(capsule.direction, 0, 2);
                float halfSegment = Mathf.Max(0f, capsule.height * 0.5f - capsule.radius);
                float along = Mathf.Clamp(local[axis], -halfSegment, halfSegment);
                Vector3 closest = Vector3.zero;
                closest[axis] = along;
                return (local - closest).magnitude <= capsule.radius;
            }

            // Other collider types use world-space bounds.
            return col.bounds.Contains(worldPoint);
        }

        private static Vector3 box_free_LocalPoint(Transform t, Vector3 worldPoint)
        {
            return t.InverseTransformPoint(worldPoint);
        }

        // A trigger stays live only while its object and parents are active and its component is
        // enabled. Disabled colliders do not count as volumes; re-enabling the trigger while the
        // player is still inside reapplies ambient. No scale-to-zero workaround is needed.
        private static bool IsTriggerLive(AmbientTriggerEntry entry)
        {
            if (entry == null || entry.Trigger == null)
                return false;

            if (!entry.Trigger.gameObject.activeInHierarchy)
                return false;

            Behaviour triggerBehaviour = ((Component)entry.Trigger) as Behaviour;
            if (triggerBehaviour != null && !triggerBehaviour.enabled)
                return false;

            return true;
        }

        // Checks whether the player's feet, waist or chest is inside a live trigger.
        private static bool TriggerContainsPlayer(AmbientTriggerEntry entry, Transform playerVisual)
        {
            if (entry == null || entry.Trigger == null || playerVisual == null)
                return false;

            if (!IsTriggerLive(entry))
                return false;

            Collider[] colliders = entry.Trigger.GetComponents<Collider>();
            if (colliders == null || colliders.Length == 0)
                return true;

            Vector3 feet = playerVisual.position;
            Vector3[] samplePoints =
            {
                feet + Vector3.up * 0.1f,
                feet + Vector3.up * 0.9f,
                feet + Vector3.up * 1.5f
            };

            for (int c = 0; c < colliders.Length; c++)
            {
                // Ignore colliders disabled by an animation.
                if (colliders[c] == null || !colliders[c].enabled)
                    continue;

                for (int p = 0; p < samplePoints.Length; p++)
                {
                    if (ColliderContainsPoint(colliders[c], samplePoints[p]))
                        return true;
                }
            }

            return false;
        }

        // Keep the current trigger when possible to avoid switching between overlapping volumes.
        private AmbientTriggerEntry PickAmbientEntry(List<AmbientTriggerEntry> entries, Transform playerVisual)
        {
            if (entries == null || entries.Count == 0)
                return null;

            if (_ambientEntry != null && entries.Contains(_ambientEntry) &&
                TriggerContainsPlayer(_ambientEntry, playerVisual))
                return _ambientEntry;

            for (int i = 0; i < entries.Count; i++)
            {
                if (TriggerContainsPlayer(entries[i], playerVisual))
                    return entries[i];
            }

            return null;
        }

        private void ApplyAmbient(AmbientManager manager, AmbientTriggerEntry entry)
        {
            if (manager == null || entry == null)
                return;

            ResolveAmbientReflection();

            // The previous manager was replaced during a stage change; discard its backup.
            if (_ambientApplied && manager != _ambientAppliedManager)
                _ambientFallbackActive = false;

            try
            {
                if (_ambientStartMethod != null)
                {
                    _ambientStartMethod.Invoke(manager, new object[] { entry.Light, entry.Shadow, entry.Duration, entry.Trigger });
                    _ambientFallbackActive = false;
                }
                else
                {
                    if (!_ambientFallbackActive)
                    {
                        _ambientBackupLight = manager.AmbientEnvLight;
                        _ambientBackupShadow = manager.AmbientEnvShadow;
                        _ambientFallbackActive = true;
                    }
                    manager.AmbientEnvLight = entry.Light;
                    manager.AmbientEnvShadow = entry.Shadow;
                }

                _ambientApplied = true;
                _ambientEntry = entry;
                _ambientAppliedManager = manager;
                _ambientOutsideLogged = false;
                Logger.LogInfo("[BRC] [AmbientTrigger Bridge] Applied ambient directly. Light: " + entry.Light + ", Shadow: " + entry.Shadow +
                    (_ambientStartMethod != null ? "" : " (color fallback)"));
            }
            catch (Exception ex)
            {
                Logger.LogWarning("[BRC] [AmbientTrigger Bridge] Could not apply ambient: " + ex.Message);
            }
        }

        // Restores the ambient state applied by this bridge.
        private void ReleaseAmbient()
        {
            if (!_ambientApplied)
                return;

            AmbientManager manager = _ambientAppliedManager;
            float duration = _ambientEntry != null ? _ambientEntry.RevertDuration : 2f;

            try
            {
                if (manager != null)
                {
                    if (_ambientFallbackActive)
                    {
                        manager.AmbientEnvLight = _ambientBackupLight;
                        manager.AmbientEnvShadow = _ambientBackupShadow;
                    }
                    else if (_ambientRevertMethod != null)
                    {
                        _ambientRevertMethod.Invoke(manager, new object[] { duration });
                    }
                    else
                    {
                        manager.RevertAmbient(duration);
                    }
                }
                Logger.LogInfo("[BRC] [AmbientTrigger Bridge] Reverted ambient.");
            }
            catch (Exception ex)
            {
                Logger.LogWarning("[BRC] [AmbientTrigger Bridge] Could not revert ambient: " + ex.Message);
            }

            _ambientApplied = false;
            _ambientFallbackActive = false;
            _ambientOwner = null;
            _ambientEntry = null;
            _ambientAppliedManager = null;
        }

        // Updates ambient after effect and collider states. Applies colors while the player is inside
        // a live trigger, and restores them when the effect ends, the player leaves, or the feature is off.
        private void UpdateAmbientBridge(Dictionary<GameObject, bool> targetStates, Transform playerVisual)
        {
            if (ForceAmbientTrigger == null || !ForceAmbientTrigger.Value || playerVisual == null)
            {
                ReleaseAmbient();
                return;
            }

            GameObject desiredOwner = null;
            AmbientTriggerEntry desiredEntry = null;
            bool anyActiveWithEntries = false;

            foreach (GameObject puppet in _activePuppets)
            {
                if (puppet == null)
                    continue;

                bool active;
                if (!targetStates.TryGetValue(puppet, out active) || !active)
                    continue;

                List<AmbientTriggerEntry> entries;
                if (!_ambientTriggerEntries.TryGetValue(puppet, out entries) || entries.Count == 0)
                    continue;

                anyActiveWithEntries = true;

                AmbientTriggerEntry candidate = PickAmbientEntry(entries, playerVisual);
                if (candidate == null)
                    continue;

                if (puppet == _ambientOwner)
                {
                    desiredOwner = puppet;
                    desiredEntry = candidate;
                    break;
                }

                if (desiredOwner == null)
                {
                    desiredOwner = puppet;
                    desiredEntry = candidate;
                }
            }

            if (desiredOwner == null)
            {
                if (anyActiveWithEntries && !_ambientOutsideLogged)
                {
                    _ambientOutsideLogged = true;
                    Logger.LogInfo("[BRC] [AmbientTrigger Bridge] The effect is active but the player is not inside any AmbientTrigger volume; nothing applied. Enlarge the trigger's collider or move it over the player.");
                }
                ReleaseAmbient();
                return;
            }

            AmbientManager manager = GetAmbientManager();
            if (manager == null)
                return; // The throttled manager lookup retries automatically.

            bool needsApply = !_ambientApplied || desiredEntry != _ambientEntry || manager != _ambientAppliedManager;
            if (needsApply)
                ApplyAmbient(manager, desiredEntry);

            _ambientOwner = desiredOwner;
        }

        private void SpawnPuppets(Transform playerVisual)
        {
            _boneMap.Clear();
            _boneCategoryMap.Clear();
            _puppetStateCache.Clear();
            _puppetSessionSeen.Clear();
            _puppetCategoryMap.Clear();
            _mainCameraFollowers.Clear();
            _hitboxPuppets.Clear();
            _ambientTriggerEntries.Clear();

            _lastBoneCount = CountBones(playerVisual);
            Logger.LogInfo("[BRC] --- Spawning Dance Wheel Effects ---");

            foreach (KeyValuePair<GameObject, EffectCategory> entry in _prefabCategoryMap)
            {
                GameObject prefab = entry.Key;
                EffectCategory category = entry.Value;
                if (prefab == null)
                    continue;

                GameObject puppet = Instantiate(prefab);
                puppet.name = prefab.name + "_" + category + "_Puppet";

                Transform[] allChildren = puppet.GetComponentsInChildren<Transform>(true);
                bool hasAuthKey = false;
                foreach (Transform child in allChildren)
                {
                    if (child.name.Equals("AuthKey", StringComparison.OrdinalIgnoreCase))
                    {
                        hasAuthKey = true;
                        break;
                    }
                }

                string logStatus = "Prefab: '" + prefab.name + "' [" + category + "] | AuthKey: " + hasAuthKey;
                if (!hasAuthKey)
                {
                    Logger.LogWarning("[BRC] " + logStatus + " -> REJECTED (No AuthKey found).");
                    DestroyImmediate(puppet);
                    continue;
                }

                Logger.LogInfo("[BRC] " + logStatus + " -> Accepted.");
                _activePuppets.Add(puppet);
                _puppetCategoryMap[puppet] = category;
                _puppetStateCache[puppet] = false;

                // Inject ambient triggers before registering player hitboxes.
                InjectAmbientTriggers(puppet);
                int hitboxCount = RegisterPlayerHitboxes(puppet);

                DanceSlot slot = _danceSlots[category];
                if (slot.WorldSpaceSpawning.Value)
                {
                    if (IsSlotEffectActive(category))
                        PlaceWorldSpacePuppet(puppet.transform, playerVisual, category);
                }
                else
                {
                    MapBonesRecursive(puppet.transform, playerVisual, false, category);
                }

                if (hitboxCount > 0)
                {
                    if (slot.WorldSpaceSpawning.Value)
                    {
                        Logger.LogInfo("[BRC] [Hitbox Bridge] Registered " + hitboxCount + " custom hitbox/script object(s) on '" + prefab.name + "'. World Space Spawning is on; recognized interaction branches will be attached to live player bones while the visual effect remains in the world.");
                    }
                    else
                    {
                        puppet.transform.SetParent(playerVisual, true);
                        _hitboxPuppets.Add(puppet);
                        Logger.LogInfo("[BRC] [Hitbox Bridge] Registered " + hitboxCount + " custom hitboxes on '" + prefab.name + "'. Parented to Player.");
                    }
                }
            }
        }

        private void PlaceWorldSpacePuppet(Transform puppetRoot, Transform playerVisual, EffectCategory category)
        {
            if (puppetRoot == null || playerVisual == null)
                return;

            Vector3 posOffset;
            Quaternion rotOffset;
            bool useBoneRotation;
            float lag;
            GetCategorySettings(category, out posOffset, out rotOffset, out useBoneRotation, out lag);

            puppetRoot.position = playerVisual.position + (playerVisual.rotation * posOffset);
            if (useBoneRotation)
                puppetRoot.rotation = playerVisual.rotation * rotOffset;
            else
                puppetRoot.rotation = Quaternion.Euler(0f, playerVisual.eulerAngles.y, 0f) * rotOffset;
            puppetRoot.localScale = Vector3.one;
            MapBonesRecursive(puppetRoot, playerVisual, true, category);
            AttachWorldSpaceHitboxBranches(puppetRoot.gameObject, playerVisual, category);
        }

        private Transform GetActiveCameraTransform()
        {
            if (Camera.main != null && Camera.main.gameObject.activeInHierarchy)
                return Camera.main.transform;

            Camera[] allCams = Camera.allCameras;
            for (int i = 0; i < allCams.Length; i++)
            {
                Camera cam = allCams[i];
                if (cam.isActiveAndEnabled && cam.targetTexture == null)
                    return cam.transform;
            }
            return null;
        }

        private void MapBonesRecursive(Transform puppetPart, Transform playerPart, bool oneShot, EffectCategory category)
        {
            if (puppetPart == null || playerPart == null)
                return;

            if (puppetPart.name.Equals("MainCamera", StringComparison.OrdinalIgnoreCase))
            {
                Vector3 cameraPosOffset;
                Quaternion cameraRotOffset;
                bool cameraUseBoneRotation;
                float cameraLag;
                GetCategorySettings(category, out cameraPosOffset, out cameraRotOffset, out cameraUseBoneRotation, out cameraLag);

                if (oneShot)
                {
                    Transform cameraTransform = GetActiveCameraTransform();
                    if (cameraTransform != null)
                    {
                        if (cameraUseBoneRotation)
                        {
                            puppetPart.position = cameraTransform.position + (cameraTransform.rotation * cameraPosOffset);
                            puppetPart.rotation = cameraTransform.rotation * cameraRotOffset;
                        }
                        else
                        {
                            Quaternion playerFacing = Quaternion.Euler(0f, playerPart.root.eulerAngles.y, 0f);
                            puppetPart.position = cameraTransform.position + (playerFacing * cameraPosOffset);
                            puppetPart.rotation = playerFacing * cameraRotOffset;
                        }
                    }
                }
                else
                {
                    _mainCameraFollowers.Add(puppetPart);
                    _boneCategoryMap[puppetPart] = category;
                }

                foreach (Transform child in puppetPart)
                    MapBonesRecursive(child, playerPart, oneShot, category);
                return;
            }

            Transform match = FindBone(playerPart, puppetPart.name);
            if (match != null)
            {
                Vector3 posOffset;
                Quaternion rotOffset;
                bool useBoneRotation;
                float lag;
                GetCategorySettings(category, out posOffset, out rotOffset, out useBoneRotation, out lag);

                if (oneShot)
                {
                    if (useBoneRotation)
                    {
                        puppetPart.position = match.position + (match.rotation * posOffset);
                        puppetPart.rotation = match.rotation * rotOffset;
                    }
                    else
                    {
                        Quaternion playerFacing = Quaternion.Euler(0f, playerPart.root.eulerAngles.y, 0f);
                        puppetPart.position = match.position + (playerFacing * posOffset);
                        puppetPart.rotation = playerFacing * rotOffset;
                    }
                }
                else
                {
                    _boneMap[puppetPart] = match;
                    _boneCategoryMap[puppetPart] = category;
                }
            }

            foreach (Transform child in puppetPart)
                MapBonesRecursive(child, playerPart, oneShot, category);
        }

        private void GetCategorySettings(EffectCategory category, out Vector3 posOffset, out Quaternion rotOffset, out bool useBoneRotation, out float lag)
        {
            DanceSlot slot = _danceSlots[category];
            posOffset = new Vector3(slot.PosX.Value, slot.PosY.Value, slot.PosZ.Value);
            rotOffset = Quaternion.Euler(slot.RotX.Value, slot.RotY.Value, slot.RotZ.Value);
            useBoneRotation = slot.UseBoneRotation.Value;
            lag = slot.PositionLag.Value;
        }

        private void UpdatePuppetLogic(Player player, Transform playerVisual)
        {
            if (_activePuppets.Count == 0)
            {
                // Restore ambient when no puppets remain.
                ReleaseAmbient();
                return;
            }

            Dictionary<GameObject, bool> targetStates = new Dictionary<GameObject, bool>();
            foreach (GameObject puppet in _activePuppets)
            {
                if (puppet == null)
                    continue;
                EffectCategory category = _puppetCategoryMap[puppet];
                bool active = IsSlotEffectActive(category);

                // A new dance session must always restart the effect. Without this, re-triggering
                // quickly (or while the previous session was still being tracked) could leave the
                // puppet "active" the whole time, so animators/particles/audio never replayed.
                if (active)
                {
                    int seenSession;
                    if (!_puppetSessionSeen.TryGetValue(puppet, out seenSession) || seenSession != _effectSessionId)
                    {
                        _puppetStateCache[puppet] = false;
                        _puppetSessionSeen[puppet] = _effectSessionId;
                    }
                }

                targetStates[puppet] = active;
            }

            foreach (GameObject puppet in _activePuppets)
            {
                if (puppet == null)
                    continue;
                EffectCategory category = _puppetCategoryMap[puppet];
                DanceSlot slot = _danceSlots[category];
                bool shouldBeActive = targetStates[puppet];
                bool wasActive = _puppetStateCache.ContainsKey(puppet) && _puppetStateCache[puppet];
                bool justActivated = shouldBeActive && !wasActive;
                if (justActivated && slot.WorldSpaceSpawning.Value)
                    PlaceWorldSpacePuppet(puppet.transform, playerVisual, category);

                // Sync hitbox parenting for normal puppets and world-space interaction branches.
                SyncHitboxParent(puppet, slot, shouldBeActive, playerVisual);
                if (slot.WorldSpaceSpawning.Value)
                    SyncWorldSpaceHitboxBranches(puppet, slot, shouldBeActive);
            }

            foreach (GameObject puppet in _activePuppets)
            {
                if (puppet == null)
                    continue;
                EffectCategory category = _puppetCategoryMap[puppet];
                DanceSlot slot = _danceSlots[category];
                bool shouldBeActive = targetStates[puppet];
                bool wasActive = _puppetStateCache.ContainsKey(puppet) && _puppetStateCache[puppet];
                bool justActivated = shouldBeActive && !wasActive;

                if (!shouldBeActive && slot.FreezeParticleKill.Value)
                    continue;
                if (slot.WorldSpaceSpawning.Value)
                    continue;

                if (!_boneMap.ContainsKey(puppet.transform) && !_mainCameraFollowers.Contains(puppet.transform))
                {
                    Vector3 posOffset;
                    Quaternion rotOffset;
                    bool useBoneRotation;
                    float lag;
                    GetCategorySettings(category, out posOffset, out rotOffset, out useBoneRotation, out lag);
                    Vector3 targetPosition;
                    Quaternion targetRotation;

                    if (useBoneRotation)
                    {
                        targetPosition = playerVisual.position + (playerVisual.rotation * posOffset);
                        targetRotation = playerVisual.rotation * rotOffset;
                    }
                    else
                    {
                        Quaternion playerFacing = Quaternion.Euler(0f, playerVisual.eulerAngles.y, 0f);
                        targetPosition = playerVisual.position + (playerFacing * posOffset);
                        targetRotation = playerFacing * rotOffset;
                    }

                    if (lag > 0.01f && !justActivated)
                    {
                        float speed = 20f / (1f + lag);
                        puppet.transform.position = Vector3.Lerp(puppet.transform.position, targetPosition, Time.deltaTime * speed);
                        puppet.transform.rotation = Quaternion.Slerp(puppet.transform.rotation, targetRotation, Time.deltaTime * speed);
                    }
                    else
                    {
                        puppet.transform.position = targetPosition;
                        puppet.transform.rotation = targetRotation;
                    }
                    puppet.transform.localScale = Vector3.one;
                }
            }

            foreach (KeyValuePair<Transform, Transform> pair in _boneMap)
            {
                if (pair.Key == null || pair.Value == null)
                    continue;

                GameObject rootPuppet = GetPuppetRoot(pair.Key);
                bool justActivated = false;
                bool shouldBeActive = false;
                EffectCategory rootCategory = EffectCategory.TOPROCK;
                if (rootPuppet != null)
                {
                    if (targetStates.TryGetValue(rootPuppet, out shouldBeActive))
                    {
                        bool wasActive = _puppetStateCache.ContainsKey(rootPuppet) && _puppetStateCache[rootPuppet];
                        justActivated = shouldBeActive && !wasActive;
                    }
                    _puppetCategoryMap.TryGetValue(rootPuppet, out rootCategory);
                }

                DanceSlot rootSlot = _danceSlots[rootCategory];
                if (!shouldBeActive && rootSlot.FreezeParticleKill.Value)
                    continue;

                EffectCategory category;
                if (_boneCategoryMap.TryGetValue(pair.Key, out category))
                {
                    Vector3 posOffset;
                    Quaternion rotOffset;
                    bool useBoneRotation;
                    float lag;
                    GetCategorySettings(category, out posOffset, out rotOffset, out useBoneRotation, out lag);
                    Vector3 targetPosition;
                    Quaternion targetRotation;

                    if (useBoneRotation)
                    {
                        targetPosition = pair.Value.position + (pair.Value.rotation * posOffset);
                        targetRotation = pair.Value.rotation * rotOffset;
                    }
                    else
                    {
                        Quaternion playerFacing = Quaternion.Euler(0f, playerVisual.root.eulerAngles.y, 0f);
                        targetPosition = pair.Value.position + (playerFacing * posOffset);
                        targetRotation = playerFacing * rotOffset;
                    }

                    if (lag > 0.01f && !justActivated)
                    {
                        float speed = 20f / (1f + lag);
                        pair.Key.position = Vector3.Lerp(pair.Key.position, targetPosition, Time.deltaTime * speed);
                        pair.Key.rotation = Quaternion.Slerp(pair.Key.rotation, targetRotation, Time.deltaTime * speed);
                    }
                    else
                    {
                        pair.Key.position = targetPosition;
                        pair.Key.rotation = targetRotation;
                    }
                }
                else
                {
                    pair.Key.position = pair.Value.position;
                    pair.Key.rotation = pair.Value.rotation;
                }
            }

            UpdateCameraFollowers(false, targetStates);
            foreach (GameObject puppet in _activePuppets)
            {
                if (puppet != null)
                    UpdateEffectState(puppet, targetStates[puppet]);
            }

            // Update ambient after effect and collider states so the volume test uses the final pose.
            UpdateAmbientBridge(targetStates, playerVisual);
        }

        private void OnBeforeRender()
        {
            if (IsEnabled == null || !IsEnabled.Value || _activePuppets.Count == 0)
                return;
            UpdateCameraFollowers(true, null);
        }

        private void UpdateCameraFollowers(bool isBeforeRender, Dictionary<GameObject, bool> currentStates)
        {
            if (_mainCameraFollowers.Count == 0)
                return;

            Transform activeCamera = GetActiveCameraTransform();
            if (activeCamera == null)
                return;

            Player player = WorldHandler.instance != null ? WorldHandler.instance.GetCurrentPlayer() : null;
            Transform playerVisual = null;
            if (player != null)
            {
                object visualObj = _characterVisualField != null ? _characterVisualField.GetValue(player) : null;
                if (visualObj != null)
                    playerVisual = ExtractTransform(visualObj);
            }

            foreach (Transform cameraFollower in _mainCameraFollowers)
            {
                if (cameraFollower == null)
                    continue;

                GameObject rootPuppet = GetPuppetRoot(cameraFollower);
                bool justActivated = false;
                bool shouldBeActive = false;
                if (rootPuppet != null)
                {
                    if (currentStates != null && currentStates.ContainsKey(rootPuppet))
                    {
                        shouldBeActive = currentStates[rootPuppet];
                        bool wasActive = _puppetStateCache.ContainsKey(rootPuppet) && _puppetStateCache[rootPuppet];
                        justActivated = shouldBeActive && !wasActive;
                    }
                    else if (_puppetStateCache.ContainsKey(rootPuppet))
                    {
                        shouldBeActive = _puppetStateCache[rootPuppet];
                    }

                    EffectCategory rootCategory;
                    if (_puppetCategoryMap.TryGetValue(rootPuppet, out rootCategory))
                    {
                        DanceSlot rootSlot = _danceSlots[rootCategory];
                        if (!shouldBeActive && rootSlot.FreezeParticleKill.Value)
                            continue;
                    }
                }

                EffectCategory category;
                if (_boneCategoryMap.TryGetValue(cameraFollower, out category))
                {
                    Vector3 posOffset;
                    Quaternion rotOffset;
                    bool useBoneRotation;
                    float lag;
                    GetCategorySettings(category, out posOffset, out rotOffset, out useBoneRotation, out lag);
                    Vector3 targetPosition;
                    Quaternion targetRotation;

                    if (useBoneRotation)
                    {
                        targetPosition = activeCamera.position + (activeCamera.rotation * posOffset);
                        targetRotation = activeCamera.rotation * rotOffset;
                    }
                    else if (playerVisual != null)
                    {
                        Quaternion playerFacing = Quaternion.Euler(0f, playerVisual.eulerAngles.y, 0f);
                        targetPosition = activeCamera.position + (playerFacing * posOffset);
                        targetRotation = playerFacing * rotOffset;
                    }
                    else
                    {
                        targetPosition = activeCamera.position + posOffset;
                        targetRotation = activeCamera.rotation * rotOffset;
                    }

                    if (lag > 0.01f && !justActivated)
                    {
                        if (!isBeforeRender)
                        {
                            float speed = 20f / (1f + lag);
                            cameraFollower.position = Vector3.Lerp(cameraFollower.position, targetPosition, Time.deltaTime * speed);
                            cameraFollower.rotation = Quaternion.Slerp(cameraFollower.rotation, targetRotation, Time.deltaTime * speed);
                        }
                    }
                    else
                    {
                        cameraFollower.position = targetPosition;
                        cameraFollower.rotation = targetRotation;
                    }
                }
            }
        }

        private void UpdateEffectState(GameObject effect, bool active)
        {
            if (effect == null)
                return;

            bool wasActive = _puppetStateCache.ContainsKey(effect) && _puppetStateCache[effect];
            if (active && !wasActive)
            {
                Animator[] animators = effect.GetComponentsInChildren<Animator>(true);
                foreach (Animator animator in animators)
                {
                    animator.Rebind();
                    animator.Update(0f);
                }

                Animation[] legacyAnimations = effect.GetComponentsInChildren<Animation>(true);
                foreach (Animation animation in legacyAnimations)
                {
                    animation.Rewind();
                    animation.Play();
                }
            }

            _puppetStateCache[effect] = active;

            ParticleSystem[] particleSystems = effect.GetComponentsInChildren<ParticleSystem>(true);
            foreach (ParticleSystem particleSystem in particleSystems)
            {
                ParticleSystem.MainModule main = particleSystem.main;
                main.cullingMode = ParticleSystemCullingMode.AlwaysSimulate;
                ParticleSystem.EmissionModule emission = particleSystem.emission;
                if (emission.enabled != active)
                    emission.enabled = active;
                if (active && !wasActive)
                    particleSystem.Play();
            }

            TrailRenderer[] trails = effect.GetComponentsInChildren<TrailRenderer>(true);
            foreach (TrailRenderer trail in trails)
            {
                if (trail.emitting != active)
                    trail.emitting = active;
                if (active && !wasActive)
                    trail.Clear();
            }

            AudioSource[] sounds = effect.GetComponentsInChildren<AudioSource>(true);
            foreach (AudioSource source in sounds)
            {
                if (active)
                {
                    if (!wasActive)
                        source.Play();
                }
                else if (source.isPlaying)
                {
                    source.Stop();
                }
            }

            Renderer[] renderers = effect.GetComponentsInChildren<Renderer>(true);
            foreach (Renderer renderer in renderers)
            {
                if (renderer is ParticleSystemRenderer || renderer is TrailRenderer)
                    continue;
                if (renderer.enabled != active)
                    renderer.enabled = active;
            }

            Camera[] cameras = effect.GetComponentsInChildren<Camera>(true);
            foreach (Camera camera in cameras)
            {
                if (camera.enabled != active)
                    camera.enabled = active;
            }

            // Keep hitbox and ambient colliders in sync with the puppet's active state.
            Collider[] colliders = effect.GetComponentsInChildren<Collider>(true);
            foreach (Collider collider in colliders)
            {
                if (collider.enabled != active)
                    collider.enabled = active;
            }
        }

        private void DestroyPuppets()
        {
            // Destroy detached world-space hitbox holders to prevent orphaned combat objects on refresh.
            foreach (KeyValuePair<GameObject, List<WorldSpaceHitboxBridge>> pair in _worldSpaceHitboxBridges)
            {
                if (pair.Value == null)
                    continue;

                foreach (WorldSpaceHitboxBridge bridge in pair.Value)
                {
                    if (bridge != null && bridge.Holder != null)
                        Destroy(bridge.Holder);
                }
            }
            _worldSpaceHitboxBridges.Clear();

            foreach (GameObject puppet in _activePuppets)
            {
                if (puppet != null)
                    Destroy(puppet);
            }

            _activePuppets.Clear();
            _puppetStateCache.Clear();
            _puppetSessionSeen.Clear();
            _puppetCategoryMap.Clear();
            _boneMap.Clear();
            _boneCategoryMap.Clear();
            _mainCameraFollowers.Clear();
            _hitboxPuppets.Clear();

            // Keep ambient applied during rebuild; UpdateAmbientBridge reapplies or releases it in the same frame.
            _ambientTriggerEntries.Clear();
        }

        private Transform ExtractTransform(object visualObj)
        {
            try
            {
                object gameObject = visualObj.GetType().GetProperty("gameObject").GetValue(visualObj, null);
                return ((GameObject)gameObject).transform;
            }
            catch
            {
                return null;
            }
        }

        private Transform FindBone(Transform root, string name)
        {
            if (root == null)
                return null;

            // Exclude the player's own hitbox objects from bone matching.
            string lowerName = root.name.ToLowerInvariant();
            if (lowerName == "hitbox" || lowerName == "hitboxleftleg" || lowerName == "hitboxrightleg" ||
                lowerName == "hitboxupperbody" || lowerName == "airialhitbox" || lowerName == "radialhitbox")
                return null;

            if (lowerName.Contains("puppet"))
                return null;
            if (root.name.EndsWith("_NPC", StringComparison.OrdinalIgnoreCase))
                return null;
            if (root.name.Equals(name, StringComparison.OrdinalIgnoreCase))
                return root;

            foreach (Transform child in root)
            {
                Transform found = FindBone(child, name);
                if (found != null)
                    return found;
            }
            return null;
        }

        private void OnDisable()
        {
            Application.onBeforeRender -= OnBeforeRender;
            DestroyPuppets();
            ReleaseAmbient();
            DanceWheelUIVisibility.Restore();
        }

        private void OnDestroy()
        {
            Application.onBeforeRender -= OnBeforeRender;
            if (_harmony != null)
                _harmony.UnpatchSelf();
            DestroyPuppets();
            ReleaseAmbient();
            DanceWheelUIVisibility.Restore();
        }
    }

    // Player input and animator helpers
    public static class DanceTools
    {
        private static readonly string[] ButtonFieldNames =
        {
            "jumpButtonNew", "jumpButtonHeld", "trick1ButtonNew", "trick2ButtonNew", "trick3ButtonNew",
            "trickButton1New", "trickButton2New", "trickButton3New", "trickButtonNew", "slideButtonNew", "slideButtonHeld",
            "boostButtonNew", "boostButtonHeld", "switchStyleButtonNew", "switchMoveStyleButtonNew",
            "moveStyleButtonNew", "equipButtonNew"
        };
        private static readonly string[] MoveFieldNames =
        {
            "moveInput", "rawMoveInput", "inputDirection"
        };
        private static readonly List<MemberInfo> JumpInputs = new List<MemberInfo>(), TrickInputs = new List<MemberInfo>(),
            SlideInputs = new List<MemberInfo>(), BoostInputs = new List<MemberInfo>(),
            StyleInputs = new List<MemberInfo>(), MoveInputs = new List<MemberInfo>();
        private static bool inputFieldsResolved = false;
        public static string LastTrigger = "";

        public static MemberInfo FindInstanceMember(Type type, string name)
        {
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
            for (Type current = type; current != null; current = current.BaseType)
            {
                FieldInfo field = current.GetField(name, flags);
                if (field != null) return field;
                PropertyInfo property = current.GetProperty(name, flags);
                if (property != null && property.GetIndexParameters().Length == 0 && property.GetGetMethod(true) != null)
                    return property;
            }
            return null;
        }

        public static object ReadMember(MemberInfo member, object instance)
        {
            if (member == null || instance == null) return null;
            FieldInfo field = member as FieldInfo;
            if (field != null) return field.GetValue(instance);
            PropertyInfo property = member as PropertyInfo;
            if (property != null && property.GetIndexParameters().Length == 0)
                return property.GetValue(instance, null);
            return null;
        }

        public static MethodBase FindPlayerMethod(string name, Type firstParameter)
        {
            foreach (MethodInfo method in typeof(Reptile.Player).GetMethods(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic))
            {
                ParameterInfo[] parameters = method.GetParameters();
                if (method.Name == name && parameters.Length > 0 && parameters[0].ParameterType == firstParameter)
                    return method;
            }
            return null;
        }

        public static Animator FindPlayerAnimator(Player player)
        {
            if (player == null) return null;
            Animator found = null;
            try
            {
                Component visual = ReadMember(FindInstanceMember(typeof(Reptile.Player), "characterVisual"), player) as Component;
                if (visual != null) found = visual.GetComponentInChildren<Animator>();
                if (found == null) found = player.GetComponentInChildren<Animator>();
            }
            catch (Exception ex)
            {
                if (Plugin.Log != null)
                    Plugin.Log.LogWarning("Could not locate player animator: " + ex.Message);
            }
            return found;
        }

        private static void AddInputMember(Type type, string name)
        {
            MemberInfo member = FindInstanceMember(type, name);
            if (member == null) return;
            Type memberType = member is FieldInfo ? ((FieldInfo)member).FieldType : ((PropertyInfo)member).PropertyType;
            if (memberType != typeof(bool)) return;
            string lower = name.ToLowerInvariant();
            if (lower.Contains("jump")) AddUnique(JumpInputs, member);
            else if (lower.Contains("trick")) AddUnique(TrickInputs, member);
            else if (lower.Contains("slide")) AddUnique(SlideInputs, member);
            else if (lower.Contains("boost")) AddUnique(BoostInputs, member);
            else if (lower.Contains("style") || lower.Contains("equip")) AddUnique(StyleInputs, member);
        }

        private static void AddUnique(List<MemberInfo> list, MemberInfo member)
        {
            if (!list.Contains(member)) list.Add(member);
        }

        public static bool HasInputSources()
        {
            if (!inputFieldsResolved)
            {
                inputFieldsResolved = true;
                Type playerType = typeof(Reptile.Player);
                const BindingFlags flags = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
                foreach (string name in ButtonFieldNames)
                    AddInputMember(playerType, name);
                foreach (string name in MoveFieldNames)
                {
                    MemberInfo member = FindInstanceMember(playerType, name);
                    if (member == null) continue;
                    Type memberType = member is FieldInfo ? ((FieldInfo)member).FieldType : ((PropertyInfo)member).PropertyType;
                    if (memberType == typeof(Vector2) || memberType == typeof(Vector3))
                        AddUnique(MoveInputs, member);
                }
                for (Type current = playerType; current != null; current = current.BaseType)
                {
                    foreach (FieldInfo field in current.GetFields(flags))
                    {
                        if (field.FieldType == typeof(bool) && field.Name.IndexOf("button", StringComparison.OrdinalIgnoreCase) >= 0)
                            AddInputMember(playerType, field.Name);
                    }
                    foreach (PropertyInfo property in current.GetProperties(flags))
                    {
                        if (property.PropertyType == typeof(bool) && property.GetIndexParameters().Length == 0 &&
                            property.Name.IndexOf("button", StringComparison.OrdinalIgnoreCase) >= 0)
                            AddInputMember(playerType, property.Name);
                    }
                }
                if (Plugin.Log != null)
                {
                    Plugin.Log.LogInfo("Dance hold input sources: Jump=" + JumpInputs.Count + ", Trick=" + TrickInputs.Count +
                        ", Slide=" + SlideInputs.Count + ", Boost=" + BoostInputs.Count + ", Style=" + StyleInputs.Count +
                        ", Move=" + MoveInputs.Count + ".");
                    if (JumpInputs.Count + TrickInputs.Count + SlideInputs.Count + BoostInputs.Count + StyleInputs.Count + MoveInputs.Count == 0)
                        Plugin.Log.LogWarning("No player input fields found - custom dances will end like vanilla dances.");
                }
            }
            return JumpInputs.Count + TrickInputs.Count + SlideInputs.Count + BoostInputs.Count +
                   StyleInputs.Count + MoveInputs.Count > 0;
        }

        private static bool AnyPressed(List<MemberInfo> members, object player)
        {
            foreach (MemberInfo member in members)
            {
                try
                {
                    object value = ReadMember(member, player);
                    if (value is bool && (bool)value)
                    {
                        LastTrigger = member.Name;
                        return true;
                    }
                }
                catch (Exception ex)
                {
                    if (Plugin.Log != null)
                        Plugin.Log.LogWarning("Could not read input member " + member.Name + ": " + ex.Message);
                }
            }
            return false;
        }

        public static bool PlayerWantsToMove(object player)
        {
            BreakoutInput ignored;
            return PlayerWantsToMove(player, out ignored);
        }

        public static bool PlayerWantsToMove(object player, out BreakoutInput action)
        {
            action = BreakoutInput.None;
            if (player == null || !HasInputSources()) return false;
            try
            {
                if (AnyPressed(JumpInputs, player)) { action = BreakoutInput.Jump; return true; }
                if (AnyPressed(TrickInputs, player)) { action = BreakoutInput.Trick; return true; }
                if (AnyPressed(SlideInputs, player)) { action = BreakoutInput.Slide; return true; }
                if (AnyPressed(BoostInputs, player)) { action = BreakoutInput.Boost; return true; }
                if (AnyPressed(StyleInputs, player)) { action = BreakoutInput.SwitchStyle; return true; }
                foreach (MemberInfo member in MoveInputs)
                {
                    object value = ReadMember(member, player);
                    Vector3 v3;
                    Vector2 v2;
                    if (value is Vector3 && (v3 = (Vector3)value).magnitude > 0.3f)
                    {
                        LastTrigger = member.Name;
                        action = BreakoutInput.Move;
                        return true;
                    }
                    if (value is Vector2 && (v2 = (Vector2)value).magnitude > 0.3f)
                    {
                        LastTrigger = member.Name;
                        action = BreakoutInput.Move;
                        return true;
                    }
                }
            }
            catch (Exception ex)
            {
                if (Plugin.Log != null)
                    Plugin.Log.LogError("Failed to read player input: " + ex);
                LastTrigger = "input read error";
                action = BreakoutInput.Move;
                return true;
            }
            return false;
        }

        private static Ability FindPlayerAbility(Player player, params string[] names)
        {
            foreach (string name in names)
            {
                try
                {
                    object value = ReadMember(FindInstanceMember(typeof(Player), name), player);
                    Ability ability = value as Ability;
                    if (ability != null) return ability;
                }
                catch (Exception ex)
                {
                    if (Plugin.Log != null)
                        Plugin.Log.LogWarning("Could not read player ability " + name + ": " + ex.Message);
                }
            }
            return null;
        }

        public static void ActivateBreakoutAbility(Player player, BreakoutInput action)
        {
            if (player == null) return;
            Ability target = null;
            switch (action)
            {
                case BreakoutInput.Trick:
                    target = player.IsGrounded() ? FindPlayerAbility(player, "groundTrickAbility") : FindPlayerAbility(player, "airTrickAbility");
                    break;
                case BreakoutInput.Slide:
                    target = FindPlayerAbility(player, "slideAbility");
                    break;
                case BreakoutInput.Boost:
                    target = FindPlayerAbility(player, "boostAbility", "boostRunAbility");
                    break;
                case BreakoutInput.SwitchStyle:
                    target = FindPlayerAbility(player, "switchMoveStyleAbility", "switchStyleAbility");
                    break;
                case BreakoutInput.Jump:
                    target = FindPlayerAbility(player, "jumpAbility", "groundJumpAbility", "airJumpAbility");
                    break;
            }
            if (target != null)
            {
                try
                {
                    player.ActivateAbility(target);
                    if (Plugin.Log != null)
                        Plugin.Log.LogInfo("Dance breakout activated " + target.GetType().Name + " for " + action + ".");
                }
                catch (Exception ex)
                {
                    if (Plugin.Log != null)
                        Plugin.Log.LogError("Failed to activate breakout ability for " + action + ": " + ex);
                }
            }
            else if (Plugin.Log != null)
            {
                Plugin.Log.LogInfo("Dance breakout: " + action + "; returning control to vanilla player input.");
            }
        }

        public static void SwapAnimatorControllerSafely(Animator animator, RuntimeAnimatorController newController, bool replayStates = true)
        {
            if (animator == null || newController == null) return;
            if (animator.runtimeAnimatorController == newController) return;
            int layerCount = animator.layerCount;
            float[] layerWeights = new float[layerCount];
            AnimatorStateInfo[] stateInfos = new AnimatorStateInfo[layerCount];
            for (int i = 0; i < layerCount; i++)
            {
                layerWeights[i] = animator.GetLayerWeight(i);
                stateInfos[i] = animator.GetCurrentAnimatorStateInfo(i);
            }
            animator.runtimeAnimatorController = newController;
            animator.Rebind();
            for (int i = 0; i < layerCount && i < animator.layerCount; i++)
            {
                animator.SetLayerWeight(i, layerWeights[i]);
                if (replayStates && stateInfos[i].fullPathHash != 0)
                    animator.Play(stateInfos[i].fullPathHash, i, stateInfos[i].normalizedTime);
            }
        }
    }

    // Bunch of Emotes support
    public static class BunchOfEmotesSupport
    {
        public static bool Installed { get; private set; } = false;
        private static object BoEPluginInstance = null;
        private static Type BoEPluginType = null;
        private static FieldInfo CustomAnimsField = null;
        private static bool Cached = false;
        private static Dictionary<string, int> GameAnimationByCustomAnimation =
            new Dictionary<string, int>(StringComparer.OrdinalIgnoreCase);

        public static void Initialize()
        {
            if (Chainloader.PluginInfos.ContainsKey("com.Dragsun.BunchOfEmotes"))
            {
                Installed = true;
                try
                {
                    BoEPluginInstance = Chainloader.PluginInfos["com.Dragsun.BunchOfEmotes"].Instance;
                    BoEPluginType = AccessTools.TypeByName("BunchOfEmotes.BunchOfEmotesPlugin");
                    if (BoEPluginType != null)
                        CustomAnimsField = BoEPluginType.GetField("myCustomAnims2", BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static);
                    if (Plugin.Log != null)
                        Plugin.Log.LogInfo("Bunch of Emotes integration initialized successfully.");
                }
                catch (Exception ex)
                {
                    if (Plugin.Log != null)
                        Plugin.Log.LogError("Failed to initialize Bunch of Emotes support: " + ex);
                }
            }
        }

        public static void CacheAnimationsIfNecessary()
        {
            if (!Installed || Cached) return;
            if (CustomAnimsField != null && BoEPluginInstance != null)
            {
                Dictionary<int, string> boeDictionary = CustomAnimsField.GetValue(null) as Dictionary<int, string>;
                if (boeDictionary != null && boeDictionary.Count > 0)
                {
                    Cached = true;
                    GameAnimationByCustomAnimation.Clear();
                    foreach (KeyValuePair<int, string> customAnim in boeDictionary)
                    {
                        if (!string.IsNullOrWhiteSpace(customAnim.Value))
                            GameAnimationByCustomAnimation[customAnim.Value.Trim()] = customAnim.Key;
                    }
                }
            }
        }

        public static bool TryGetGameAnimationForCustomAnimation(string customAnim, out int gameAnim)
        {
            gameAnim = 0;
            if (!Installed || string.IsNullOrWhiteSpace(customAnim)) return false;
            CacheAnimationsIfNecessary();
            return GameAnimationByCustomAnimation.TryGetValue(customAnim.Trim(), out gameAnim);
        }
    }

    /// <summary>
    /// Tracks the Dance Wheel dance performed by the local player, from the moment the slot is confirmed
    /// until the player breaks out. It drives the effect session and holds custom animation poses.
    /// </summary>
    public static class DanceHold
    {
        private const float ReleaseDelay = 0.2f;
        private const float ArmTimeout = 2.5f;
        private const float RestoreCooldown = 0.25f;
        private const int MaxRestores = 8;
        private static readonly FieldInfo playerField = AccessTools.Field(typeof(Ability), "p");
        private static readonly MemberInfo characterSelectSpotMember = DanceTools.FindInstanceMember(typeof(Reptile.Player), "inCharacterSelectSpot");
        private static readonly MemberInfo sequenceStateMember = DanceTools.FindInstanceMember(typeof(Reptile.Player), "sequenceState");
        private static float startTime;
        private static bool armed;
        private static int suppressFrame = -1;

        private static bool abilityStopped, snapshotValid, verifyRequested;
        private static int mismatchFrames, restoreCount, blockedLogCount;
        private static float lastRestoreTime;
        private static Animator holdAnimator;
        private static RuntimeAnimatorController holdController;
        private static int holdStateHash;
        private static float lastNorm, lastLength, lastSpeed = 1f, lastSampleTime;

        public static Player Holder;
        public static int Hash;
        public static int Slot = -1;
        public static bool PoseProtected;
        public static string ReleaseReason = "player input";
        public static bool Active { get { return Holder != null && Hash != 0; } }

        private static void ResetTracking()
        {
            armed = false;
            abilityStopped = false;
            snapshotValid = false;
            verifyRequested = false;
            mismatchFrames = 0;
            restoreCount = 0;
            blockedLogCount = 0;
            lastRestoreTime = 0f;
            holdAnimator = null;
            holdController = null;
            holdStateHash = 0;
            lastNorm = 0f;
            lastLength = 0f;
            lastSpeed = 1f;
            lastSampleTime = 0f;
        }

        public static void Clear()
        {
            int endingSlot = Slot;
            if (endingSlot >= 0 && Plugin.Instance != null)
                Plugin.Instance.EndEffectSession(endingSlot);

            Holder = null;
            Hash = 0;
            Slot = -1;
            PoseProtected = false;
            ResetTracking();
        }

        public static void Release(string reason)
        {
            if (Active && Plugin.Log != null)
                Plugin.Log.LogInfo("Dance hold released (" + reason + ").");
            Clear();
        }

        public static Player GetPlayer(DanceAbility dance)
        {
            return dance != null && playerField != null ? playerField.GetValue(dance) as Player : null;
        }

        private static bool IsLocalPlayer(Player player)
        {
            Player local = WorldHandler.instance != null ? WorldHandler.instance.GetCurrentPlayer() : null;
            return local == null || local == player;
        }

        public static void ClearFor(DanceAbility dance)
        {
            Player player = GetPlayer(dance);
            if (Holder == null || player == null || player == Holder)
                Clear();
        }

        public static void NoteAbilityStarting(Player player)
        {
            if (!Active || player != Holder) return;
            suppressFrame = Time.frameCount;
            Release("ability started");
        }

        public static void NoteBlockedCall(int requestedHash)
        {
            verifyRequested = true;
            if (blockedLogCount < 3)
            {
                blockedLogCount++;
                if (Plugin.Log != null)
                    Plugin.Log.LogInfo("Held dance blocked a PlayAnim request (hash " + requestedHash + ").");
            }
        }

        public static void TryBegin(DanceAbility dance)
        {
            if (dance == null || !Plugin.ModEnabled) { Clear(); return; }
            if (suppressFrame == Time.frameCount) { Clear(); return; }
            if (dance.state != DanceAbility.State.CHOSEN && dance.state != DanceAbility.State.DANCE && dance.state != DanceAbility.State.END) { Clear(); return; }
            if (dance.danceNumber < 0 || dance.danceNumber > 5) { Clear(); return; }

            Player player = GetPlayer(dance);
            if (player == null) { Clear(); return; }
            if (!IsLocalPlayer(player)) return;

            object spot = DanceTools.ReadMember(characterSelectSpotMember, player);
            bool atCharacterSelectSpot = spot is bool ? (bool)spot :
                spot is UnityEngine.Object ? (UnityEngine.Object)spot != null : spot != null;
            if (atCharacterSelectSpot) { Clear(); return; }

            bool effectWanted = Plugin.IsSlotEffectEnabled(dance.danceNumber);
            bool poseWanted = Plugin.IsCustomDanceAnimation(dance.danceNumber) && DanceTools.HasInputSources();
            if (!effectWanted && !poseWanted) { Clear(); return; }

            int[] hashes = DanceAbility_Init_Patch.GetDanceHashes(dance);
            if (hashes == null || dance.danceNumber >= hashes.Length) { Clear(); return; }
            int selectedHash = hashes[dance.danceNumber];

            if (Active && Holder == player && Hash == selectedHash && Slot == dance.danceNumber)
                return;

            ResetTracking();
            Holder = player;
            Hash = selectedHash;
            Slot = dance.danceNumber;
            PoseProtected = poseWanted;
            startTime = Time.time;
            holdAnimator = DanceTools.FindPlayerAnimator(player);
            if (Plugin.Instance != null)
                Plugin.Instance.BeginEffectSession(dance.danceNumber);

            if (Plugin.Log != null)
                Plugin.Log.LogInfo("Dance session started (slot " + dance.danceNumber + ", effect " + (effectWanted ? "armed" : "off") +
                    ", custom pose hold " + (poseWanted ? "on" : "off") + ").");
        }

        public static void OnAbilityStopped(DanceAbility dance)
        {
            Player player = GetPlayer(dance);
            if (!(Active && Holder == player))
                TryBegin(dance);
            if (!Active || Holder != player) return;

            abilityStopped = true;

            // Vanilla dances can keep looping after DanceAbility stops. Continue tracking breakout
            // input without modifying the animation; Pre Delay runs during the loop and Delay starts
            // only when the player actually breaks out.
            bool hasInputSources = DanceTools.HasInputSources();
            bool originalDance = !Plugin.IsCustomDanceAnimation(dance.danceNumber);
            bool slotEffectEnabled = Plugin.IsSlotEffectEnabled(dance.danceNumber);
            if (originalDance && slotEffectEnabled && hasInputSources)
            {
                if (Plugin.Log != null)
                    Plugin.Log.LogInfo("Original dance ability window ended; continuing effect timing until player breakout (slot " + dance.danceNumber + ").");
                return;
            }

            bool keep = hasInputSources && (PoseProtected || !Plugin.StopEffectsWithVanillaEnd);
            if (!keep)
            {
                Release("vanilla dance ended");
                return;
            }

            if (Plugin.Log != null)
                Plugin.Log.LogInfo("Dance ability ended; hold active (pose " + (PoseProtected ? "protected" : "not protected") +
                    ", snapshot " + (snapshotValid ? "ok" : "missing") + ").");
        }

        public static bool ShouldRelease()
        {
            if (!Plugin.ModEnabled) { ReleaseReason = "mod disabled"; return true; }
            if (!Holder.IsGrounded()) { ReleaseReason = "left the ground"; return true; }
            if (Time.time - startTime < ReleaseDelay) return false;

            BreakoutInput action;
            bool wants = DanceTools.PlayerWantsToMove(Holder, out action);
            if (!armed)
            {
                if (!wants) armed = true;
                else if (Time.time - startTime < ArmTimeout) return false;
            }
            if (!wants) return false;
            ReleaseReason = "player input: " + action + " via " + DanceTools.LastTrigger;
            return true;
        }

        public static void Tick()
        {
            if (!Active) return;
            try
            {
                if (!Plugin.ModEnabled) { Release("mod disabled"); return; }
                if (Time.timeScale <= 0f) return;
                object seq = DanceTools.ReadMember(sequenceStateMember, Holder);
                if (seq != null && seq.ToString() != "NONE") { Release("sequence started"); return; }
                if (ShouldRelease()) { Release(ReleaseReason); return; }
                if (PoseProtected) WatchPose();
            }
            catch (Exception ex)
            {
                if (Plugin.Log != null)
                    Plugin.Log.LogError("Dance hold update failed, releasing: " + ex);
                Clear();
            }
        }

        private static void WatchPose()
        {
            if (holdAnimator == null)
                holdAnimator = DanceTools.FindPlayerAnimator(Holder);
            Animator anim = holdAnimator;
            if (anim == null || anim.layerCount == 0) return;

            if (!abilityStopped)
            {
                if (!anim.IsInTransition(0))
                {
                    AnimatorStateInfo info = anim.GetCurrentAnimatorStateInfo(0);
                    if (info.fullPathHash != 0)
                    {
                        holdController = anim.runtimeAnimatorController;
                        holdStateHash = info.fullPathHash;
                        snapshotValid = true;
                        SamplePose(info);
                    }
                }
                return;
            }

            if (!snapshotValid) return;
            bool sameController = anim.runtimeAnimatorController == holdController;
            bool samePose = sameController &&
                anim.GetCurrentAnimatorStateInfo(0).fullPathHash == holdStateHash &&
                (!anim.IsInTransition(0) || anim.GetNextAnimatorStateInfo(0).fullPathHash == holdStateHash);
            if (samePose)
            {
                SamplePose(anim.GetCurrentAnimatorStateInfo(0));
                mismatchFrames = 0;
                verifyRequested = false;
                return;
            }

            mismatchFrames++;
            if (mismatchFrames < (verifyRequested ? 1 : 2)) return;
            if (Time.time - lastRestoreTime < RestoreCooldown) return;
            RestorePose(anim, sameController);
        }

        private static void SamplePose(AnimatorStateInfo info)
        {
            lastNorm = info.normalizedTime;
            lastLength = info.length;
            lastSpeed = info.speed;
            lastSampleTime = Time.time;
        }

        private static void RestorePose(Animator anim, bool sameController)
        {
            if (restoreCount >= MaxRestores)
            {
                Release("pose keeps being overridden by something else");
                return;
            }

            restoreCount++;
            lastRestoreTime = Time.time;
            mismatchFrames = 0;
            verifyRequested = false;
            if (!sameController)
                DanceTools.SwapAnimatorControllerSafely(anim, holdController, false);

            float resume = lastNorm;
            if (lastLength > 0.0001f)
                resume += Mathf.Max(0f, Time.time - lastSampleTime) * lastSpeed / lastLength;
            anim.Play(holdStateHash, 0, resume);
            anim.Update(0f);
            lastNorm = resume;
            lastSampleTime = Time.time;
            if (Plugin.Log != null)
                Plugin.Log.LogInfo("Held dance pose restored (" + (sameController ? "state" : "controller + state") +
                    ", restore " + restoreCount + "/" + MaxRestores + ", resumed at " + resume.ToString("0.00") + ").");
        }
    }

    // Harmony patches
    [HarmonyPatch(typeof(DanceAbility), nameof(DanceAbility.Init))]
    public static class DanceAbility_Init_Patch
    {
        private static readonly FieldInfo danceHashesField = AccessTools.Field(typeof(DanceAbility), "danceHashes");

        public static void Postfix(DanceAbility __instance)
        {
            if (!Plugin.ModEnabled) return;
            ApplyDanceHashes(__instance);
        }

        internal static int[] GetDanceHashes(DanceAbility instance)
        {
            if (danceHashesField == null || instance == null) return null;
            return danceHashesField.GetValue(instance) as int[];
        }

        internal static void ApplyDanceHashes(DanceAbility instance)
        {
            int[] hashes = GetDanceHashes(instance);
            if (hashes == null || hashes.Length < 6) return;
            for (int i = 0; i < 6; i++)
                hashes[i] = Plugin.ResolveAnimationHash(Plugin.GetSlotAnimation(i));
        }
    }

    [HarmonyPatch(typeof(DanceAbility), nameof(DanceAbility.OnStartAbility))]
    public static class DanceAbility_OnStartAbility_Patch
    {
        public static void Prefix(DanceAbility __instance)
        {
            DanceHold.ClearFor(__instance);
            if (!Plugin.ModEnabled) return;
            DanceAbility_Init_Patch.ApplyDanceHashes(__instance);
        }
    }

    [HarmonyPatch(typeof(DanceAbility), nameof(DanceAbility.SetState))]
    public static class DanceAbility_SetState_Hold_Patch
    {
        public static void Postfix(DanceAbility __instance, DanceAbility.State setState)
        {
            if (!Plugin.ModEnabled || __instance == null)
                return;
            if (setState == DanceAbility.State.CHOSEN)
                DanceHold.TryBegin(__instance);
            else if (setState == DanceAbility.State.CANCEL)
                DanceHold.ClearFor(__instance);
        }
    }

    [HarmonyPatch(typeof(DanceAbility), nameof(DanceAbility.OnStopAbility))]
    public static class DanceAbility_OnStopAbility_Patch
    {
        public static void Postfix(DanceAbility __instance)
        {
            DanceHold.OnAbilityStopped(__instance);
        }
    }

    [HarmonyPatch]
    [HarmonyPriority(Priority.First)]
    [HarmonyBefore("com.Dragsun.BunchOfEmotes")]
    public static class Player_PlayAnim_Hold_Patch
    {
        public static MethodBase TargetMethod() { return DanceTools.FindPlayerMethod("PlayAnim", typeof(int)); }

        public static bool Prepare()
        {
            bool found = TargetMethod() != null;
            if (!found && Plugin.Log != null)
                Plugin.Log.LogWarning("Player.PlayAnim(int, ...) not found - held dances cannot block idle requests.");
            return found;
        }

        public static bool Prefix(Reptile.Player __instance, object[] __args)
        {
            if (!DanceHold.Active || !DanceHold.PoseProtected || __instance != DanceHold.Holder) return true;
            int requested = __args != null && __args.Length > 0 && __args[0] is int ? (int)__args[0] : 0;
            if (requested == DanceHold.Hash) return true;
            if (DanceHold.ShouldRelease())
            {
                DanceHold.Release(DanceHold.ReleaseReason);
                return true;
            }
            DanceHold.NoteBlockedCall(requested);
            return false;
        }
    }

    [HarmonyPatch]
    public static class Player_ActivateAbility_Release_Patch
    {
        public static MethodBase TargetMethod() { return DanceTools.FindPlayerMethod("ActivateAbility", typeof(Ability)); }
        public static bool Prepare() { return TargetMethod() != null; }

        public static bool Prefix(Reptile.Player __instance, object[] __args)
        {
            object ability = __args != null && __args.Length > 0 ? __args[0] : null;

            // Block spray/locked-combo activation before its animation; hit-bounce is patched separately.
            if (Plugin.ModEnabled && ability != null)
            {
                string abilityTypeName = ability.GetType().Name;

                if (Plugin.BlockLockedComboEnabled &&
                    abilityTypeName.IndexOf("SprayEnemiesAbility", StringComparison.OrdinalIgnoreCase) >= 0)
                {
                    return false;
                }

                // Block shield-bash knockback before the ability starts.
                if (Plugin.BlockShieldBashKnockbackEnabled && AbilityBlockingHelpers.IsShieldBashKnockback(ability))
                {
                    return false;
                }
            }

            // Only allowed abilities notify DanceHold; blocked abilities leave the held dance untouched.
            if (DanceHold.Active && __instance == DanceHold.Holder && ability != null)
                DanceHold.NoteAbilityStarting(__instance);

            return true;
        }
    }

    // Reflection handles Reptile visibility differences for KnockbackAbility.knockbackType and p.
    public static class AbilityBlockingHelpers
    {
        public static bool IsShieldBashKnockback(object ability)
        {
            if (ability == null ||
                ability.GetType().Name.IndexOf("KnockbackAbility", StringComparison.OrdinalIgnoreCase) < 0)
                return false;

            MemberInfo knockbackTypeMember = DanceTools.FindInstanceMember(ability.GetType(), "knockbackType");
            object knockbackType = DanceTools.ReadMember(knockbackTypeMember, ability);
            return knockbackType != null &&
                string.Equals(knockbackType.ToString(), "SHIELDBASH", StringComparison.OrdinalIgnoreCase);
        }

        public static void StopCurrentAbility(object knockbackAbility)
        {
            if (knockbackAbility == null)
                return;

            MemberInfo playerMember = DanceTools.FindInstanceMember(knockbackAbility.GetType(), "p");
            object player = DanceTools.ReadMember(playerMember, knockbackAbility);
            if (player == null)
                return;

            const BindingFlags flags = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic;
            MethodInfo stopMethod = null;
            for (Type current = player.GetType(); current != null && stopMethod == null; current = current.BaseType)
            {
                stopMethod = current.GetMethod("StopCurrentAbility", flags | BindingFlags.DeclaredOnly,
                    null, Type.EmptyTypes, null);
            }

            if (stopMethod == null)
            {
                if (Plugin.Log != null)
                    Plugin.Log.LogWarning("Could not find Player.StopCurrentAbility for the shield-bash fallback blocker.");
                return;
            }

            try
            {
                stopMethod.Invoke(player, null);
            }
            catch (Exception ex)
            {
                if (Plugin.Log != null)
                    Plugin.Log.LogWarning("Could not stop shield-bash knockback: " + ex.Message);
            }
        }
    }

    // Patch every bool-returning Trigger overload and report the hit as handled to skip teleport/bounce.
    [HarmonyPatch]
    public static class HitBounceAbility_Trigger_Block_Patch
    {
        private static IEnumerable<MethodBase> GetTriggerMethods()
        {
            Type hitBounceType = AccessTools.TypeByName("Reptile.HitBounceAbility");
            if (hitBounceType == null)
                yield break;

            const BindingFlags flags = BindingFlags.Instance | BindingFlags.Static |
                                       BindingFlags.Public | BindingFlags.NonPublic;
            foreach (MethodInfo method in hitBounceType.GetMethods(flags))
            {
                if (method.Name == "Trigger" && method.ReturnType == typeof(bool))
                    yield return method;
            }
        }

        public static IEnumerable<MethodBase> TargetMethods()
        {
            return GetTriggerMethods();
        }

        public static bool Prepare()
        {
            bool found = GetTriggerMethods().Any();
            if (!found && Plugin.Log != null)
                Plugin.Log.LogWarning("HitBounceAbility.Trigger(bool-returning overloads) not found - locked-combo hit-bounce blocking is unavailable.");
            return found;
        }

        public static bool Prefix(ref bool __result)
        {
            if (!Plugin.ModEnabled || !Plugin.BlockLockedComboEnabled)
                return true;

            __result = true;
            return false;
        }
    }

    // Fallback for shield-bash knockback started outside Player.ActivateAbility.
    [HarmonyPatch]
    public static class KnockbackAbility_OnStartAbility_Block_Patch
    {
        public static MethodBase TargetMethod()
        {
            Type knockbackType = AccessTools.TypeByName("Reptile.KnockbackAbility");
            return knockbackType != null
                ? AccessTools.Method(knockbackType, "OnStartAbility")
                : null;
        }

        public static bool Prepare()
        {
            bool found = TargetMethod() != null;
            if (!found && Plugin.Log != null)
                Plugin.Log.LogWarning("KnockbackAbility.OnStartAbility not found - shield-bash fallback blocking is unavailable.");
            return found;
        }

        public static bool Prefix(object __instance)
        {
            if (!Plugin.ModEnabled || !Plugin.BlockShieldBashKnockbackEnabled ||
                !AbilityBlockingHelpers.IsShieldBashKnockback(__instance))
                return true;

            AbilityBlockingHelpers.StopCurrentAbility(__instance);
            return false;
        }
    }

    // Hide Dance Wheel UI (reflection-based).
    // Every component this hides is remembered so it can be switched back on when the wheel
    // closes, before it opens again, when the setting is turned off, or when the plugin unloads.
    public static class DanceWheelUIVisibility
    {
        private sealed class HiddenEntry
        {
            public Component Comp;
            public PropertyInfo EnabledProperty;
        }

        private static readonly List<HiddenEntry> Hidden = new List<HiddenEntry>();

        public static void Hide(DanceAbilityUI ui)
        {
            if (ui == null) return;

            // Start from a clean state so nothing is ever left disabled by an earlier call.
            Restore();

            foreach (Component comp in ui.GetComponentsInChildren<Component>(true))
            {
                if (comp == null) continue;
                string typeName = comp.GetType().Name;
                if (!(typeName.Contains("Image") || typeName.Contains("Text") || typeName.Contains("Graphic") || typeName.Contains("Renderer") || typeName.Contains("Sprite")))
                    continue;

                PropertyInfo prop = comp.GetType().GetProperty("enabled", BindingFlags.Public | BindingFlags.Instance);
                if (prop == null || !prop.CanWrite || !prop.CanRead || prop.PropertyType != typeof(bool))
                    continue;

                // Only remember components that were enabled, so Restore never enables
                // something that was originally disabled.
                bool wasEnabled;
                try { wasEnabled = (bool)prop.GetValue(comp, null); }
                catch { continue; }
                if (!wasEnabled) continue;

                prop.SetValue(comp, false, null);
                Hidden.Add(new HiddenEntry { Comp = comp, EnabledProperty = prop });
            }
        }

        public static void Restore()
        {
            if (Hidden.Count == 0) return;

            for (int i = 0; i < Hidden.Count; i++)
            {
                HiddenEntry entry = Hidden[i];
                if (entry == null || entry.Comp == null) continue; // destroyed by Unity
                try
                {
                    entry.EnabledProperty.SetValue(entry.Comp, true, null);
                }
                catch (Exception ex)
                {
                    if (Plugin.Log != null)
                        Plugin.Log.LogWarning("Could not restore Dance Wheel UI component: " + ex.Message);
                }
            }
            Hidden.Clear();
        }
    }

    [HarmonyPatch(typeof(DanceAbilityUI), nameof(DanceAbilityUI.Activate))]
    public static class DanceAbilityUI_Activate_Patch
    {
        // Make sure nothing from a previous open is still hidden.
        public static void Prefix()
        {
            DanceWheelUIVisibility.Restore();
        }

        public static void Postfix(DanceAbilityUI __instance)
        {
            if (!Plugin.ModEnabled || !Plugin.HideDanceWheelUIEnabled)
                return;

            try
            {
                DanceWheelUIVisibility.Hide(__instance);
            }
            catch (Exception ex)
            {
                if (Plugin.Log != null)
                    Plugin.Log.LogError("Failed to hide Dance Wheel UI: " + ex);
            }
        }
    }

    [HarmonyPatch(typeof(DanceAbilityUI), nameof(DanceAbilityUI.Deactivate))]
    public static class DanceAbilityUI_Deactivate_Patch
    {
        public static void Postfix()
        {
            DanceWheelUIVisibility.Restore();
        }
    }
}