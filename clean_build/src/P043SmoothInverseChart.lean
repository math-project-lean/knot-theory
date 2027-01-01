import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A genuine smooth inverse chart obtained from the usual inverse
function theorem on an open region with bijective derivative. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
open Set Function
open scoped Topology ContDiff Manifold
namespace P043SmoothInverseChart
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (f : E→F) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
  (hD : ∀p∈U,Bijective (fderiv ℝ f p))

def derivative (p : E) (hp : p∈U) : E≃L[ℝ]F :=
  (LinearEquiv.ofBijective (fderiv ℝ f p).toLinearMap (hD p hp)).toContinuousLinearEquiv

theorem derivative_read (p : E) (hp : p∈U) :
    (derivative f U hD p hp).toContinuousLinearMap=fderiv ℝ f p := rfl

include hU hf in
theorem hasDerivative (p : E) (hp : p∈U) :
    HasFDerivAt f (derivative f U hD p hp).toContinuousLinearMap p :=
  ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt

def homeomorph (p : E) (hp : p∈U) : OpenPartialHomeomorph E F :=
  ((hf.contDiffAt (hU.mem_nhds hp)).toOpenPartialHomeomorph f
    (hasDerivative f U hU hf hD p hp) (by simp)).restrOpen U hU

theorem homeomorph_value (p : E) (hp : p∈U) :
    (homeomorph f U hU hf hD p hp : E→F)=f := rfl

theorem homeomorph_source (p : E) (hp : p∈U) :
    (homeomorph f U hU hf hD p hp).source⊆U := fun _ h=>h.2

theorem homeomorph_mem (p : E) (hp : p∈U) : p∈(homeomorph f U hU hf hD p hp).source :=
  ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source
    (hf.contDiffAt (hU.mem_nhds hp)) (hasDerivative f U hU hf hD p hp) (by simp),hp⟩

def chart (p : E) (hp : p∈U) : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞ := by
  let e := homeomorph f U hU hf hD p hp
  refine {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }
  · exact (hf.mono (homeomorph_source f U hU hf hD p hp)).contMDiffOn
  · intro z hz
    have hs : e.symm z∈U := homeomorph_source f U hU hf hD p hp (e.map_target hz)
    have hd : HasFDerivAt e (derivative f U hD (e.symm z) hs).toContinuousLinearMap (e.symm z) :=
      hasDerivative f U hU hf hD (e.symm z) hs
    have he : ContDiffAt ℝ ∞ e (e.symm z) := hf.contDiffAt (hU.mem_nhds hs)
    exact (e.contDiffAt_symm hz hd he).contMDiffAt.contMDiffWithinAt

theorem chart_mem (p : E) (hp : p∈U) : p∈(chart f U hU hf hD p hp).source :=
  homeomorph_mem f U hU hf hD p hp

theorem chart_source (p : E) (hp : p∈U) : (chart f U hU hf hD p hp).source⊆U :=
  homeomorph_source f U hU hf hD p hp

theorem chart_value (p : E) (hp : p∈U) (q : E) : chart f U hU hf hD p hp q=f q := rfl

#print axioms chart
end P043SmoothInverseChart

namespace P043SmoothInverseChart.Manifold
open Bundle _root_.Manifold
universe uM uN uE uF uH uK uG
variable {M : Type uM} [TopologicalSpace M]
  {N : Type uN} [TopologicalSpace N]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type uH} [TopologicalSpace H] [ChartedSpace H M]
  {K : Type uK} [TopologicalSpace K] [ChartedSpace K N]
  {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] [FiniteDimensional ℝ G]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
  (C : PartialDiffeomorph I 𝓘(ℝ,G) M G ∞)
  (D : PartialDiffeomorph J 𝓘(ℝ,G) N G ∞)
  (f : M→N) (hf : ContMDiff I J ∞ f)
  (hdf : ∀p,Bijective (mfderiv I J f p : E→L[ℝ]F))

def coordinate : G→G := D ∘ f ∘ C.symm
def window : Set G := C.target∩(f ∘ C.symm)⁻¹' D.source

include hf in
theorem window_open : IsOpen (window I J C D f) :=
  (hf.continuous.comp_continuousOn C.symm.toOpenPartialHomeomorph.continuousOn).isOpen_inter_preimage
    C.open_target D.open_source

include hf in
theorem coordinate_smooth : ContDiffOn ℝ ∞ (coordinate I J C D f) (window I J C D f) := by
  have h0 : ContMDiffOn 𝓘(ℝ,G) J ∞ (f∘C.symm) C.target :=
    hf.comp_contMDiffOn C.symm.contMDiffOn_toFun
  exact (D.contMDiffOn_toFun.comp (h0.mono inter_subset_left) (fun _ h=>h.2)).contDiffOn

include hf hdf in
theorem coordinate_bijective (z : G) (hz : z∈window I J C D f) :
    Bijective (fderiv ℝ (coordinate I J C D f) z) := by
  have hC : IsLocalDiffeomorphAt 𝓘(ℝ,G) I ∞ C.symm z :=
    ⟨C.symm,hz.1,fun _ _=>rfl⟩
  have hD : IsLocalDiffeomorphAt J 𝓘(ℝ,G) ∞ D (f (C.symm z)) :=
    ⟨D,hz.2,fun _ _=>rfl⟩
  have hCdiff := hC.mdifferentiableAt (by simp)
  have hfdiff := (hf (C.symm z)).mdifferentiableAt (by simp)
  have hDdiff := hD.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z hDdiff (hfdiff.comp z hCdiff)
  change (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,G) (coordinate I J C D f) z : G→L[ℝ]G)=_ at hchain
  rw [mfderiv_comp z hfdiff hCdiff] at hchain
  have hb : Bijective (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,G) (coordinate I J C D f) z) := by
    rw [hchain]
    exact (hD.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      ((hdf (C.symm z)).comp (hC.mfderivToContinuousLinearEquiv (by simp)).bijective)
  have heq : fderiv ℝ (coordinate I J C D f) z=
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) (coordinate I J C D f z)).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ,G) 𝓘(ℝ,G) (coordinate I J C D f) z).comp
          (NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm.toContinuousLinearMap) := by
    rw [mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (coordinate I J C D f) z v=
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) (coordinate I J C D f z))
        ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (coordinate I J C D f z)).symm
          (fderiv ℝ (coordinate I J C D f) z
            ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z)
              ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm v))))
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  rw [heq]
  exact (NormedSpace.fromTangentSpace (𝕜:=ℝ) (coordinate I J C D f z)).bijective.comp
    (hb.comp (NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm.bijective)

variable (p : M) (hp : p∈C.source) (hfp : f p∈D.source)

include hp hfp in
theorem coordinate_center : C p∈window I J C D f := by
  refine ⟨C.map_source hp,?_⟩
  change f (C.symm (C p))∈D.source
  erw [C.left_inv hp]
  exact hfp

def coordinateChart : PartialDiffeomorph 𝓘(ℝ,G) 𝓘(ℝ,G) G G ∞ :=
  P043SmoothInverseChart.chart (coordinate I J C D f) (window I J C D f)
    (window_open I J C D f hf) (coordinate_smooth I J C D f hf)
    (coordinate_bijective I J C D f hf hdf) (C p) (coordinate_center I J C D f p hp hfp)

def chart : PartialDiffeomorph I J M N ∞ :=
  C.trans ((coordinateChart I J C D f hf hdf p hp hfp).trans D.symm)

theorem chart_mem : p∈(chart I J C D f hf hdf p hp hfp).source := by
  let c := coordinateChart I J C D f hf hdf p hp hfp
  refine ⟨hp,P043SmoothInverseChart.chart_mem (coordinate I J C D f)
    (window I J C D f) (window_open I J C D f hf) (coordinate_smooth I J C D f hf)
    (coordinate_bijective I J C D f hf hdf) (C p) (coordinate_center I J C D f p hp hfp),?_⟩
  change coordinate I J C D f (C p)∈D.target
  change D (f (C.symm (C p)))∈D.target
  erw [C.left_inv hp]
  exact D.map_source hfp

theorem chart_read (q : M) (hq : q∈(chart I J C D f hf hdf p hp hfp).source) :
    chart I J C D f hf hdf p hp hfp q=f q := by
  have hU := P043SmoothInverseChart.chart_source (coordinate I J C D f)
    (window I J C D f) (window_open I J C D f hf) (coordinate_smooth I J C D f hf)
    (coordinate_bijective I J C D f hf hdf) (C p) (coordinate_center I J C D f p hp hfp) hq.2.1
  change D.symm (D (f (C.symm (C q))))=f q
  erw [D.left_inv hU.2]
  exact congrArg f (C.left_inv hq.1)

include hf hdf hp hfp in
theorem localDiffeomorph : IsLocalDiffeomorphAt I J ∞ f p :=
  ⟨chart I J C D f hf hdf p hp hfp,chart_mem I J C D f hf hdf p hp hfp,
    fun q hq=>(chart_read I J C D f hf hdf p hp hfp q hq).symm⟩

#print axioms localDiffeomorph
end P043SmoothInverseChart.Manifold
