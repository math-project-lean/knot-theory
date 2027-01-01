import P037OrientedGeometry
import P053KernelApplication
import P053E28CoarseCutoff

/-! The actual two orientation charts partition one raw chart. A common
global profile is therefore counted exactly once when its two original
coarse cutoff squares are added. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace P053.RefinedCoarseSquare
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037NativeAtlas P037OrientedCharts P037OrientedGeometry P038.Cutoffs P053E28
universe u v w
variable {M ι : Type u} [TopologicalSpace M] [T2Space M]
  {EM : Type v} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type w} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) {d : ℕ} [NeZero d]


theorem diffeo_readback
    (e : PartialDiffeomorph I 𝓘(ℝ,NativeE d) M (NativeE d) ∞)
    (f : M → ℝ) (v : NativeE d → ℝ) (φ : M → ℝ)
    (hf : ∀ z ∈ e.target, f (e.symm z) = v z)
    (hv : ∀ z ∈ e.target, v z = φ (e.symm z))
    (p : M) (hp : p ∈ e.source) : f p = φ p := by
  have hz := e.map_source hp
  have h := (hf (e p) hz).trans (hv (e p) hz)
  have he : e.symm (e p) = p := e.left_inv hp
  exact (congrArg f he).symm.trans (h.trans (congrArg φ he))

theorem diffeo_zero
    (e : PartialDiffeomorph I 𝓘(ℝ,NativeE d) M (NativeE d) ∞)
    (f : M → ℝ) (K : Set (NativeE d)) (hK : K ⊆ e.target)
    (hf : ∀ p, p ∉ e.symm '' K → f p = 0)
    (p : M) (hp : p ∉ e.source) : f p = 0 := by
  apply hf p
  rintro ⟨z,hz,rfl⟩
  exact hp (e.map_target (hK hz))

variable
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE d) M (NativeE d) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (cal : CalibrationData I C)
local notation "plusC" => P037OrientedGeometry.charts I C cal
local notation "A" => P037OrientedGeometry.atlas I C cal cover
variable (i : ι) {K : Bool → Set (NativeE d)}
  (c : ∀ b, NativeCutoff (P037OrientedGeometry.atlas I C cal cover) (i,b) (K b))

theorem on_source (φ : M → ℝ)
    (hread : ∀ (b : Bool) (z : NativeE d), z ∈ (A).domain (i,b) →
      (c b).value z = φ ((A).projection (i,b) z))
    (b : Bool) (p : M) (hp : p ∈ (plusC (i,b)).source) :
    coarseCutoff (M := M) («A» := P037OrientedGeometry.atlas I C cal cover) (i := (i,b)) (K := K b) (c b) p = φ p := by
  p053_kernel_application (diffeo_readback (M := M) (EM := EM) (HM := HM) (d := d) I (plusC (i,b)))
    [coarseCutoff (M := M) («A» := P037OrientedGeometry.atlas I C cal cover) (i := (i,b)) (K := K b) (c b), (c b).value, φ,
      coarseCutoff_on (M := M) («A» := P037OrientedGeometry.atlas I C cal cover) (i := (i,b)) (K := K b) (c b), hread b, p, hp]

theorem off_source (b : Bool) (p : M) (hp : p ∉ (plusC (i,b)).source) :
    coarseCutoff (M := M) («A» := P037OrientedGeometry.atlas I C cal cover) (i := (i,b)) (K := K b) (c b) p = 0 := by
  p053_kernel_application (diffeo_zero (M := M) (EM := EM) (HM := HM) (d := d) I (plusC (i,b)))
    [coarseCutoff (M := M) («A» := P037OrientedGeometry.atlas I C cal cover) (i := (i,b)) (K := K b) (c b), (c b).carrier, (c b).carrier_subset,
      coarseCutoff_zero_outside (M := M) («A» := P037OrientedGeometry.atlas I C cal cover) (i := (i,b)) (K := K b) (c b), p, hp]

theorem source_unique (p : M) (a b : Bool)
    (ha : p ∈ (plusC (i,a)).source) (hb : p ∈ (plusC (i,b)).source) : a = b := by
  have ha0 : p ∈ signSource I C cal.sign i a := by
    simpa only [P037OrientedGeometry.charts,refinedChart_source] using ha
  have hb0 : p ∈ signSource I C cal.sign i b := by
    simpa only [P037OrientedGeometry.charts,refinedChart_source] using hb
  have hsa := signSource_value I C cal.sign i a p ha0
  have hsb := signSource_value I C cal.sign i b p hb0
  have he : signValue a = signValue b := hsa.symm.trans hsb
  cases a <;> cases b
  · rfl
  · norm_num [signValue] at he
  · norm_num [signValue] at he
  · rfl

theorem square (φ : M → ℝ)
    (hread : ∀ (b : Bool) (z : NativeE d), z ∈ (A).domain (i,b) →
      (c b).value z = φ ((A).projection (i,b) z))
    (hsupport : ∀ p, φ p ≠ 0 → p ∈ (C i).source) (p : M) :
    (∑ b : Bool, coarseCutoff (M := M) («A» := P037OrientedGeometry.atlas I C cal cover) (i := (i,b)) (K := K b) (c b) p ^ 2) = φ p ^ 2 := by
  classical
  by_cases hp : p ∈ (C i).source
  · have hex : ∃ b : Bool, p ∈ (plusC (i,b)).source := by
      rcases sq_eq_one_iff.mp (cal.square i ⟨p,hp⟩) with h | h
      · refine ⟨true,?_⟩
        rw [P037OrientedGeometry.charts,refinedChart_source]
        exact ⟨⟨p,hp⟩,h,rfl⟩
      · refine ⟨false,?_⟩
        rw [P037OrientedGeometry.charts,refinedChart_source]
        exact ⟨⟨p,hp⟩,h,rfl⟩
    obtain ⟨b,hbp0⟩ := hex
    rw [Finset.sum_eq_single b]
    · rw [on_source I C cover cal i c φ hread b p hbp0]
    · intro a _ hab
      have hna : p ∉ (plusC (i,a)).source := fun ha =>
        hab (source_unique I C cal i p a b ha hbp0)
      rw [off_source I C cover cal i c a p hna,zero_pow (by omega)]
    · simp
  · have hφ : φ p = 0 := by
      by_contra hn
      exact hp (hsupport p hn)
    rw [hφ,zero_pow (by omega)]
    apply Finset.sum_eq_zero
    intro b _
    have hnb : p ∉ (plusC (i,b)).source := by
      intro hb
      rw [P037OrientedGeometry.charts,refinedChart_source] at hb
      exact hp (signSource_subset I C cal.sign i b hb)
    rw [off_source I C cover cal i c b p hnb,zero_pow (by omega)]

#print axioms square
end P053.RefinedCoarseSquare
