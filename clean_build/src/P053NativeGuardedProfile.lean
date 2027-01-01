import P053NativeCutoffWithin
import CutoffCoefficientExtension
import P053E28CoarseCutoff

/-! Actual internal refinements whose support and enlarged guards remain
inside the unit neighborhood of the original global guard. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 150000
open Set Function Filter
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.NativeGuardedProfile
open P038.Cutoffs P053E28
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (i : A.Chart)
  (ψ : NativeCutoff A i (∅ : Set A.Model)) (f : M → ℝ)

def profile : A.Model → ℝ := coefficientExtension (A.domain i) ψ.value (f ∘ A.projection i)

theorem profile_on (z : A.Model) (hz : z ∈ A.domain i) :
    profile A i ψ f z = ψ.value z * f (A.projection i z) :=
  coefficientExtension_on _ _ z hz

theorem profile_support : tsupport (profile A i ψ f) ⊆ ψ.carrier :=
  coefficientExtension_support ψ.compact_carrier ψ.value ψ.support_subset _

theorem profile_compact : HasCompactSupport (profile A i ψ f) :=
  ψ.compact_carrier.of_isClosed_subset isClosed_closure (profile_support A i ψ f)

theorem profile_smooth
    (hf : ContDiffOn ℝ ∞ (f ∘ A.projection i) (A.domain i)) :
    ContDiff ℝ ∞ (profile A i ψ f) :=
  coefficientExtension_smooth (A.domain_open i) ψ.compact_carrier ψ.carrier_subset
    ψ.value ψ.smooth ψ.support_subset _ hf

theorem profile_range (hf : ∀ q, 0 ≤ f q ∧ f q ≤ 1) (z : A.Model) :
    0 ≤ profile A i ψ f z ∧ profile A i ψ f z ≤ 1 := by
  by_cases hz : z ∈ A.domain i
  · rw [profile_on A i ψ f z hz]
    refine ⟨mul_nonneg (ψ.range z).1 (hf _).1,?_⟩
    simpa using mul_le_mul (ψ.range z).2 (hf _).2 (hf _).1 (by norm_num : (0:ℝ) ≤ 1)
  · have h0 : profile A i ψ f z = 0 := by
      simp only [profile,coefficientExtension,Set.indicator_of_notMem hz]
    rw [h0]
    norm_num

theorem profile_invariant (g : ZMod (A.order i)) (z : A.Model)
    (hz : z ∈ A.domain i) :
    profile A i ψ f (A.deck i g z) = profile A i ψ f z := by
  rw [profile_on A i ψ f _ (A.deck_mem i g z hz), profile_on A i ψ f z hz,
    ψ.invariant g z hz, A.deck_projection i g z hz]

theorem profile_support_projection (z : A.Model)
    (hz : z ∈ tsupport (profile A i ψ f)) : A.projection i z ∈ tsupport f := by
  have hzD := ψ.carrier_subset (profile_support A i ψ f hz)
  by_contra h
  have hp := (A.projection_continuous i).continuousAt ((A.domain_open i).mem_nhds hzD)
  have hf0 : ∀ᶠ y in 𝓝 z, f (A.projection i y) = 0 :=
    hp.eventually (notMem_tsupport_iff_eventuallyEq.mp h)
  have he : profile A i ψ f =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [(A.domain_open i).mem_nhds hzD,hf0] with y hy hfz
    rw [profile_on A i ψ f y hy,hfz,mul_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hz

variable (g : M → ℝ)

def guardRegion : Set A.Model := A.domain i ∩ (A.projection i) ⁻¹' interior {q | g q = 1}

theorem guardRegion_open : IsOpen (guardRegion A i g) :=
  (A.projection_continuous i).isOpen_inter_preimage (A.domain_open i) isOpen_interior

theorem guardRegion_domain : guardRegion A i g ⊆ A.domain i := inter_subset_left

theorem guardRegion_invariant (a : ZMod (A.order i)) (z : A.Model)
    (hz : z ∈ guardRegion A i g) : A.deck i a z ∈ guardRegion A i g := by
  refine ⟨A.deck_mem i a z hz.1,?_⟩
  change A.projection i (A.deck i a z) ∈ interior {q | g q = 1}
  rw [A.deck_projection i a z hz.1]
  exact hz.2

theorem profile_support_guardRegion
    (hg : ∀ᶠ q in 𝓝ˢ (tsupport f), g q = 1) :
    tsupport (profile A i ψ f) ⊆ guardRegion A i g := by
  intro z hz
  refine ⟨ψ.carrier_subset (profile_support A i ψ f hz),?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  exact hg.filter_mono (nhds_le_nhdsSet (profile_support_projection A i ψ f z hz))

def inner
    (hs : ContDiffOn ℝ ∞ (f ∘ A.projection i) (A.domain i))
    (hr : ∀ q, 0 ≤ f q ∧ f q ≤ 1) : NativeCutoff A i (∅ : Set A.Model) where
  value := profile A i ψ f
  carrier := tsupport (profile A i ψ f)
  plateau := ∅
  compact_carrier := profile_compact A i ψ f
  carrier_subset := (profile_support A i ψ f).trans ψ.carrier_subset
  open_plateau := isOpen_empty
  contains := subset_rfl
  plateau_subset := empty_subset _
  smooth := profile_smooth A i ψ f hs
  support_subset := subset_rfl
  range := profile_range A i ψ f hr
  one := by intro z hz; exact False.elim hz
  invariant := profile_invariant A i ψ f

variable (hs : ContDiffOn ℝ ∞ (f ∘ A.projection i) (A.domain i))
  (hr : ∀ q, 0 ≤ f q ∧ f q ≤ 1)
  (hg : ∀ᶠ q in 𝓝ˢ (tsupport f), g q = 1)

def middle : NativeCutoff A i (inner A i ψ f hs hr).carrier :=
  NativeCutoffWithin.cutoff A i (guardRegion A i g) (guardRegion_open A i g)
    (guardRegion_domain A i g) (guardRegion_invariant A i g)
    _ (profile_compact A i ψ f) (profile_support_guardRegion A i ψ f g hg)

theorem middle_carrier : (middle A i ψ f g hs hr hg).carrier ⊆ guardRegion A i g :=
  NativeCutoffWithin.cutoff_carrier A i (guardRegion A i g) (guardRegion_open A i g)
    (guardRegion_domain A i g) (guardRegion_invariant A i g)
    _ (profile_compact A i ψ f) (profile_support_guardRegion A i ψ f g hg)

def outer : NativeCutoff A i (middle A i ψ f g hs hr hg).carrier :=
  NativeCutoffWithin.cutoff A i (guardRegion A i g) (guardRegion_open A i g)
    (guardRegion_domain A i g) (guardRegion_invariant A i g)
    _ (middle A i ψ f g hs hr hg).compact_carrier (middle_carrier A i ψ f g hs hr hg)

theorem outer_carrier : (outer A i ψ f g hs hr hg).carrier ⊆ guardRegion A i g :=
  NativeCutoffWithin.cutoff_carrier A i (guardRegion A i g) (guardRegion_open A i g)
    (guardRegion_domain A i g) (guardRegion_invariant A i g)
    _ (middle A i ψ f g hs hr hg).compact_carrier (middle_carrier A i ψ f g hs hr hg)

def nested : NestedCutoffs A i (∅ : Set A.Model) :=
  ⟨inner A i ψ f hs hr,middle A i ψ f g hs hr hg,outer A i ψ f g hs hr hg⟩

theorem outer_original_guard (z : A.Model) :
    (nested A i ψ f g hs hr hg).outer.value z =
      g (A.projection i z) * (nested A i ψ f g hs hr hg).outer.value z := by
  by_cases hz : z ∈ (outer A i ψ f g hs hr hg).carrier
  · have h1 : g (A.projection i z) = 1 := by
      change A.projection i z ∈ {q : M | g q = 1}
      exact interior_subset (outer_carrier A i ψ f g hs hr hg hz).2
    rw [h1,one_mul]
  · have h0 := cutoff_zero_of_out (outer A i ψ f g hs hr hg).support_subset hz
    change (outer A i ψ f g hs hr hg).value z = g (A.projection i z) * (outer A i ψ f g hs hr hg).value z
    rw [h0,mul_zero]

theorem outer_support_original :
    A.projection i '' (nested A i ψ f g hs hr hg).outer.carrier ⊆ tsupport g := by
  rintro q ⟨z,hz,rfl⟩
  have h1 : g (A.projection i z) = 1 := by
    change A.projection i z ∈ {q : M | g q = 1}
    exact interior_subset (outer_carrier A i ψ f g hs hr hg hz).2
  exact subset_tsupport g (by change g (A.projection i z) ≠ 0; rw [h1]; exact one_ne_zero)

#print axioms profile_support_guardRegion
#print axioms nested
#print axioms outer_original_guard
#print axioms outer_support_original
end P053.NativeGuardedProfile
