import P029LocalAllCells
import P029AugmentationComparison

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029LocalComplex
open SC01 DR01 SC20Actual SC22 P022Homological P023LocalIntegration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (O : TopologicalSpace.Opens (SC01.Filled x d n))
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localRelative x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localRelative x d n hn V q) := fun _ => inferInstance

theorem absolute_complex_smul (q : ℕ) (c : ℂ) (a : localForms x d n hn O q) :
    originalAbsolute x d n hn O q (c • a) = c • originalAbsolute x d n hn O q a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply SSet.chainComplex_hom_ext
  intro s
  have hs : (originalSpecies x d n hn O).ιChainComplex s ≫
      (c • originalAbsolute x d n hn O q a) =
    c • ((originalSpecies x d n hn O).ιChainComplex s ≫ originalAbsolute x d n hn O q a) := by
    apply ModuleCat.hom_ext
    ext r
    rfl
  rw [hs]
  unfold originalAbsolute
  rw [ι_cochainOfValues,ι_cochainOfValues]
  apply ModuleCat.hom_ext
  ext r
  change r.down • simplexIntegral O q s.val (originalSmoothWitness x d n hn O q s) (c • a) =
    c • (r.down • simplexIntegral O q s.val (originalSmoothWitness x d n hn O q s) a)
  rw [simplexIntegral_smul,smul_comm]

theorem relative_complex_smul (q : ℕ) (c : ℂ) (a : localRelative x d n hn O q) :
    originalRelative x d n hn O q (c • a) = c • originalRelative x d n hn O q a := by
  apply (cancel_epi (((originalPair x d n hn O).chainComplexπ rationalCoeff).f q)).mp
  change relativeForget (originalPair x d n hn O) q (originalRelative x d n hn O q (c • a)) = _
  rw [originalRelative_forget]
  have hs : ∀ b : RelativeCochain (originalPair x d n hn O) q,
      ((originalPair x d n hn O).chainComplexπ rationalCoeff).f q ≫ (c • b) =
        c • relativeForget (originalPair x d n hn O) q b := by
    intro b
    apply ModuleCat.hom_ext
    ext z
    rfl
  rw [hs,originalRelative_forget]
  exact absolute_complex_smul x d n hn O q c a.val

def absolute (q : ℕ) : localForms x d n hn O q →ₗ[ℂ] Cochain (originalSpecies x d n hn O) q where
  toFun := originalAbsolute x d n hn O q
  map_add' := originalAbsolute_add x d n hn O q
  map_smul' := absolute_complex_smul x d n hn O q

def relative (q : ℕ) : localRelative x d n hn O q →ₗ[ℂ] RelativeCochain (originalPair x d n hn O) q where
  toFun := originalRelative x d n hn O q
  map_add' := P023OriginalLocalIntegration.relative_add x d n hn O q
  map_smul' := relative_complex_smul x d n hn O q

abbrev absD (q : ℕ) := P029Augmentation.differential ((originalSpecies x d n hn O).chainComplex rationalCoeff) q
abbrev relD (q : ℕ) := P029Augmentation.differential ((originalPair x d n hn O).chainComplex rationalCoeff) q

theorem absolute_chain (q : ℕ) (a : localForms x d n hn O q) :
    absD x d n hn O q (absolute x d n hn O q a) =
      absolute x d n hn O (q+1) (localD x d n hn O q a) :=
  originalAbsolute_stokes x d n hn O q a

theorem relative_chain (q : ℕ) (a : localRelative x d n hn O q) :
    relD x d n hn O q (relative x d n hn O q a) =
      relative x d n hn O (q+1) (localRelativeD x d n hn O q a) :=
  originalRelative_stokes x d n hn O q a

variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
variable (s : Finset (P023DR04Labels.Label x d n hn raw))
local notation "W" => DR02RelativeWeightedOpenExtension.W x d n hn raw s

theorem absolute_comparison (hs : s.Nonempty) : P029FiniteFiltration.ComparisonWitness
    (fun q => localForms x d n hn W q) (fun q => Cochain (originalSpecies x d n hn W) q)
    (fun q => (localD x d n hn W q).toAddMonoidHom)
    (fun q => (absD x d n hn W q).toAddMonoidHom)
    (fun q => (absolute x d n hn W q).toAddMonoidHom) :=
  P029Local.all_absolute_comparison x d n hn raw s hs

theorem relative_comparison (hs : s.Nonempty) : P029FiniteFiltration.ComparisonWitness
    (fun q => localRelative x d n hn W q) (fun q => RelativeCochain (originalPair x d n hn W) q)
    (fun q => (localRelativeD x d n hn W q).toAddMonoidHom)
    (fun q => (relD x d n hn W q).toAddMonoidHom)
    (fun q => (relative x d n hn W q).toAddMonoidHom) :=
  P029Local.all_relative_comparison x d n hn raw s hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029LocalComplex
