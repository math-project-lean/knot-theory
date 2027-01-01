import CutoffsNested

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter
open scoped ContDiff Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P038.Cutoffs

section Extension
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def coefficientExtension (U : Set X) (χ : X → ℝ) (v : X → Y) : X → Y :=
  U.indicator (fun x => χ x • v x)

theorem coefficientExtension_support {U K : Set X} (hK : IsCompact K)
    (χ : X → ℝ) (hχK : tsupport χ ⊆ K) (v : X → Y) :
    tsupport (coefficientExtension U χ v) ⊆ K := by
  classical
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  apply hx
  by_cases hxU : x ∈ U
  · rw [coefficientExtension,Set.indicator_of_mem hxU]
    have hz : χ x = 0 := by
      by_contra h
      exact hn (hχK (subset_tsupport χ h))
    rw [hz,zero_smul]
  · exact Set.indicator_of_notMem hxU _

theorem coefficientExtension_smooth {U K : Set X} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (χ : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (v : X → Y) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiff ℝ ∞ (coefficientExtension U χ v) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · have hprod := hχ.contDiffOn.smul hv
    apply (hprod.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
    exact Filter.mem_of_superset (hU.mem_nhds hx)
      (fun y hy => Set.indicator_of_mem hy _)
  · have hxK : x ∉ K := fun h => hx (hKU h)
    apply contDiffAt_const.congr_of_eventuallyEq
    apply Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hxK)
    intro y hy
    have hs := coefficientExtension_support (U := U) hK χ hχK v
    by_contra hn
    exact hy (hs (subset_tsupport _ hn))

@[simp] theorem coefficientExtension_on {U : Set X} (χ : X → ℝ) (v : X → Y)
    (x : X) (hx : x ∈ U) : coefficientExtension U χ v x = χ x • v x :=
  Set.indicator_of_mem hx _

theorem coefficientExtension_eq_original {U : Set X} (χ : X → ℝ) (v : X → Y)
    (x : X) (hx : x ∈ U) (hχx : χ x = 1) : coefficientExtension U χ v x = v x := by
  rw [coefficientExtension_on χ v x hx,hχx,one_smul]

end Extension

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Genuine native coefficient extended by its produced outer cutoff;
all boundary derivatives vanish, including across the native chart boundary. -/
theorem NativeCutoff.coefficientExtension (c : NativeCutoff A i K)
    (v : A.Model → Y) (hv : ContDiffOn ℝ ∞ v (A.domain i)) :
    ContDiff ℝ ∞ (coefficientExtension (A.domain i) c.value v) ∧
      tsupport (coefficientExtension (A.domain i) c.value v) ⊆ c.carrier ∧
      ∀ x ∈ c.plateau, coefficientExtension (A.domain i) c.value v x = v x :=
  ⟨coefficientExtension_smooth (A.domain_open i) c.compact_carrier c.carrier_subset
      c.value c.smooth c.support_subset v hv,
    coefficientExtension_support c.compact_carrier c.value c.support_subset v,
    fun x hx => coefficientExtension_eq_original c.value v x
      (c.carrier_subset (c.plateau_subset hx)) (c.one x hx)⟩

end P038.Cutoffs
