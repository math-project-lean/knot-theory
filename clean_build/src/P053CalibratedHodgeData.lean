import P026GG34ActualMetricPort
import P037CalibratedHodge
import P037DiffeomorphicNativeAtlas
import KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG37
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxErrors 1
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped BigOperators ContDiff Topology Matrix Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CalibratedHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open P026Hodge

universe u v
abbrev FourModel := EuclideanSpace ℝ (Fin 4)
abbrev FourForm (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  FourModel [⋀^Fin 2]→L[ℝ] W

private def coord : FourCoordinates FourModel := ContinuousLinearEquiv.refl ℝ FourModel
def e4 : Module.Basis (Fin 4) ℝ FourModel :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

private def dualWedge (k : Fin 6) : FourForm ℝ := pointwiseTwoFormBasis coord k

private theorem dualWedge_readback (k j : Fin 6) :
    actualTwoFormFrameCoefficient (dualWedge k) e4 j = if k = j then 1 else 0 := by
  have hb : coordinateFrame coord = (e4 : Fin 4 → FourModel) := by
    funext q
    simp [coordinateFrame, coord, e4, OrthonormalBasis.coe_toBasis]
  rw [← hb]
  exact pointwiseTwoFormBasis_frame coord k j

/-- Fixed real dual wedge tensored with its actual coefficient. Its bound
follows from the exact scalar-right operator norm on alternating maps. -/
private def insertWedge (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (k : Fin 6) : W →L[ℝ] FourForm W :=
  ({ toFun := (dualWedge k).smulRight
     map_add' := by
       intro a b
       ext t
       simp only [ContinuousAlternatingMap.smulRight_apply,
         ContinuousAlternatingMap.add_apply, smul_add]
     map_smul' := by
       intro c a
       ext t
       simp only [ContinuousAlternatingMap.smulRight_apply,
         ContinuousAlternatingMap.smul_apply, RingHom.id_apply]
       exact smul_comm _ _ _
    } : W →ₗ[ℝ] FourForm W).mkContinuous ‖dualWedge k‖ (by
      intro a
      change ‖(dualWedge k).toContinuousMultilinearMap.smulRight a‖ ≤ ‖dualWedge k‖ * ‖a‖
      exact le_of_eq (ContinuousMultilinearMap.norm_smulRight _ _))

/-- Exact matrix minor of the canonical complementary pair and dual wedge,
without a hidden reference to the intended global star. -/
private def entry (G : Matrix (Fin 4) (Fin 4) ℝ) (k l : Fin 6) : ℝ :=
  let p := complementaryPair k
  G⁻¹ (pairFirst l) (pairFirst p) * G⁻¹ (pairSecond l) (pairSecond p) -
    G⁻¹ (pairFirst l) (pairSecond p) * G⁻¹ (pairSecond l) (pairFirst p)

private theorem inverseGramHodge_one {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : Fin 6 → W) :
    inverseGramHodge (1 : Matrix (Fin 4) (Fin 4) ℝ) c =
      actualTwoFormCoefficientHodge c := by
  funext k
  simp only [inverseGramHodge, Matrix.det_one, inv_one, Real.sqrt_one,
    nativeTwoFormCoefficientPullback_one, one_smul]

/-- In the actual positive inverse-square-root frame the metric Gram is I.
Transport the six real alternating coefficients (both times) instead of
assuming smoothness of that pointwise frame. -/
theorem inverseGramHodge_involutive {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G P : Matrix (Fin 4) (Fin 4) ℝ) (hp : 0 < P.det)
    (hG : P.transpose * G * P = 1) (c : Fin 6 → W) :
    inverseGramHodge G (inverseGramHodge G c) = c := by
  have hpU : IsUnit P.det := isUnit_iff_ne_zero.mpr (ne_of_gt hp)
  apply nativeTwoFormCoefficientPullback_injective P P⁻¹ (P.mul_nonsing_inv hpU)
  have h (a : Fin 6 → W) :=
    inverseGramHodge_pullback P 1 G hp hG a
  rw [h, inverseGramHodge_one, h, inverseGramHodge_one,
    actualTwoFormCoefficientHodge_twice]


private theorem insertWedge_apply (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (k : Fin 6) (a : W) :
    insertWedge W k a = (dualWedge k).smulRight a := rfl

/-- The normed endomorphism calculation is made on the literal four-model
first, so no semireducible dependent chart casts enter the finite sum. -/
def fixedStar {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : Matrix (Fin 4) (Fin 4) ℝ)
    (ev : Fin 6 → FourForm W →L[ℝ] W) : FourForm W →L[ℝ] FourForm W :=
  Real.sqrt G.det • ∑ k : Fin 6, ∑ l : Fin 6,
    entry G k l • (insertWedge W k).comp (ev l)

theorem fixedStar_coefficients {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : Matrix (Fin 4) (Fin 4) ℝ) (ev : Fin 6 → FourForm W →L[ℝ] W)
    (T : FourForm W) (he : ∀ l, ev l T = actualTwoFormFrameCoefficient T e4 l) :
    actualTwoFormFrameCoefficient (fixedStar G ev T) e4 =
      inverseGramHodge G (actualTwoFormFrameCoefficient T e4) := by
  funext j
  let w := ![e4 (pairFirst j),e4 (pairSecond j)]
  have hd (k : Fin 6) : dualWedge k w = if k = j then 1 else 0 := dualWedge_readback k j
  have lhsEval : actualTwoFormFrameCoefficient (fixedStar G ev T) e4 j =
      Real.sqrt G.det • ∑ k : Fin 6, ∑ l : Fin 6,
        entry G k l • ((if k = j then (1 : ℝ) else 0) • ev l T) := by
    change fixedStar G ev T w = _
    simp only [fixedStar, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply, insertWedge_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smulRight_apply, hd]
  rw [lhsEval]
  have collapse :
      (∑ k : Fin 6, ∑ l : Fin 6, entry G k l • ((if k = j then (1 : ℝ) else 0) • ev l T)) =
        ∑ l : Fin 6, entry G j l • ev l T := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hne
      simp only [if_neg hne, zero_smul, smul_zero, Finset.sum_const_zero]
    · exact fun hk => (hk (Finset.mem_univ j)).elim
  rw [collapse]
  simp only [he, entry, inverseGramHodge, actualTwoFormCoefficientHodge,
    actualTwoFormCoefficientPullback]

theorem fixedStar_smooth {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : FourModel → Matrix (Fin 4) (Fin 4) ℝ) (U : Set FourModel)
    (ev : Fin 6 → FourForm W →L[ℝ] W)
    (hd : ContDiffOn ℝ ∞ (fun z => (g z).det) U)
    (hp : ∀ z ∈ U, 0 < (g z).det)
    (hi : ∀ a b : Fin 4, ContDiffOn ℝ ∞ (fun z => (g z)⁻¹ a b) U) :
    ContDiffOn ℝ ∞ (fun z => fixedStar (g z) ev) U := by
  letI : NormedSpace ℝ (FourForm W) := ContinuousAlternatingMap.instNormedSpace
  letI : NormedSpace ℝ (FourForm W →L[ℝ] FourForm W) := ContinuousLinearMap.toNormedSpace
  unfold fixedStar
  refine (hd.sqrt (fun z hz => ne_of_gt (hp z hz))).smul ?_
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.sum
  intro l _
  let p := complementaryPair k
  change ContDiffOn ℝ ∞ (fun z =>
    ((g z)⁻¹ (pairFirst l) (pairFirst p) * (g z)⁻¹ (pairSecond l) (pairSecond p) -
      (g z)⁻¹ (pairFirst l) (pairSecond p) * (g z)⁻¹ (pairSecond l) (pairFirst p)) •
      (insertWedge W k).comp (ev l)) U
  exact (((hi (pairFirst l) (pairFirst p)).mul (hi (pairSecond l) (pairSecond p))).sub
    ((hi (pairFirst l) (pairSecond p)).mul (hi (pairSecond l) (pairFirst p)))).smul
      contDiffOn_const


/- The finite-matrix construction above is generalized from the fixed P030
supplier to the unchanged four-dimensional raw cover. Orientation is the
actual locally constant calibration; it is not replaced by raw positivity. -/
section Cover
universe w r
variable {M : Type u} [TopologicalSpace M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {ι : Type u}
  (C : ι → PartialDiffeomorph I (𝓡 4) M FourModel ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
variable (V : ι → Type v) [∀ i : ι, NormedAddCommGroup (V i)]
  [∀ i : ι, InnerProductSpace ℝ (V i)] (g : NativeMetricData (P037NativeAtlas.ofDiffeomorphicCover I C covers))
  (ε : ι → FourModel → ℝ)

private def slot (i : ι) (l : Fin 6) : FourForm (V i) →L[ℝ] V i :=
  Geometry.GG37.alternatingEvaluation (P037NativeAtlas.ofDiffeomorphicCover I C covers) V i ![e4 (pairFirst l),e4 (pairSecond l)]

private theorem gram_exact (i : ι) (z : FourModel) :
    P026Hodge.metricGram e4 (g.tensor i z) = (SourcePositiveMetricGram.metricGram e4 (g.tensor i z)) := by
  ext a b
  simp only [P026Hodge.metricGram, LinearMap.BilinForm.toMatrix_apply,
    SourcePositiveMetricGram.metricGram] <;> rfl

def positiveStar (i : ι) (z : FourModel) : FourForm (V i) →L[ℝ] FourForm (V i) :=
  fixedStar ((SourcePositiveMetricGram.metricGram e4 (g.tensor i z))) (slot I C covers V i)

theorem positiveStar_coefficients (i : ι) (z : FourModel) (T : FourForm (V i)) :
    actualTwoFormFrameCoefficient (positiveStar I C covers V g i z T) e4 =
      inverseGramHodge ((SourcePositiveMetricGram.metricGram e4 (g.tensor i z))) (actualTwoFormFrameCoefficient T e4) :=
  fixedStar_coefficients ((SourcePositiveMetricGram.metricGram e4 (g.tensor i z))) (slot I C covers V i) T (fun l => rfl)

theorem positiveStar_smooth (i : ι) :
    ContDiffOn ℝ ∞ (positiveStar I C covers V g i) ((C i).target) := by
  have hdet : ContDiffOn ℝ ∞ (fun z => ((SourcePositiveMetricGram.metricGram e4 (g.tensor i z))).det) ((C i).target) :=
    Geometry.GG37.nativeGramDet_smooth (P037NativeAtlas.ofDiffeomorphicCover I C covers) g i
  have hpos (z : FourModel) (hz : z ∈ (C i).target) : 0 < ((SourcePositiveMetricGram.metricGram e4 (g.tensor i z))).det :=
    SourcePositiveMetricGram.metricGram_det_pos e4 (g.tensor i z)
      (g.symmetric i z hz) (g.positive i z hz)
  have hi (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z => ((SourcePositiveMetricGram.metricGram e4 (g.tensor i z)))⁻¹ a b) ((C i).target) :=
    Geometry.GG37.nativeInverseGramEntry_smooth (P037NativeAtlas.ofDiffeomorphicCover I C covers) g i a b
  exact fixedStar_smooth (fun z => SourcePositiveMetricGram.metricGram e4 (g.tensor i z)) ((C i).target) (slot I C covers V i) hdet hpos hi

theorem positiveStar_involution (i : ι) (z : FourModel)
    (hz : z ∈ (C i).target) (T : FourForm (V i)) :
    positiveStar I C covers V g i z (positiveStar I C covers V g i z T) = T := by
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    e4.toMatrix (fun k : Fin 4 => Geometry.GG37.nativeMetricFrame (P037NativeAtlas.ofDiffeomorphicCover I C covers) g i z k)
  have h := Geometry.GG37.nativeMetricFrame_positive_Gram (P037NativeAtlas.ofDiffeomorphicCover I C covers) g i z hz
  have hp : 0 < P.det := h.1
  have hG : P.transpose * ((SourcePositiveMetricGram.metricGram e4 (g.tensor i z))) * P = 1 := h.2
  apply twoForm_eq_of_six_frame_values e4
  intro k
  have hc := positiveStar_coefficients I C covers V g i z
    (positiveStar I C covers V g i z T)
  have hc1 := positiveStar_coefficients I C covers V g i z T
  have hc2 := congrArg (inverseGramHodge (SourcePositiveMetricGram.metricGram e4 (g.tensor i z))) hc1
  have hc3 := inverseGramHodge_involutive (SourcePositiveMetricGram.metricGram e4 (g.tensor i z)) P hp hG
    (actualTwoFormFrameCoefficient T e4)
  exact congrFun (hc.trans (hc2.trans hc3)) k

def star (i : ι) (z : FourModel) : FourForm (V i) →L[ℝ] FourForm (V i) :=
  ε i z • positiveStar I C covers V g i z

theorem star_readback (i : ι) (z : FourModel) (T : FourForm (V i)) :
    star I C covers V g ε i z T =
      P037Hodge.calibratedHodge e4 (g.tensor i z) (ε i z) T := by
  apply twoForm_eq_of_six_frame_values e4
  intro k
  have hc := congrFun (positiveStar_coefficients I C covers V g i z T) k
  have hd := congrFun (P037Hodge.calibratedHodge_coefficients e4 (g.tensor i z) (ε i z) T) k
  change (ε i z) • actualTwoFormFrameCoefficient (positiveStar I C covers V g i z T) e4 k = _
  rw [hc,hd,gram_exact]
  simp only [P037Hodge.calibratedCoefficients, inverseGramHodge, smul_smul]

theorem star_smooth (hε : ∀ i, ContDiffOn ℝ ∞ (ε i) ((C i).target)) (i : ι) :
    ContDiffOn ℝ ∞ (star I C covers V g ε i) ((C i).target) := by
  letI : NormedSpace ℝ (FourForm (V i)) := ContinuousAlternatingMap.instNormedSpace
  letI : NormedSpace ℝ (FourForm (V i) →L[ℝ] FourForm (V i)) := ContinuousLinearMap.toNormedSpace
  exact (hε i).smul (positiveStar_smooth I C covers V g i)

theorem star_involution (hε : ∀ i z, z ∈ (C i).target → (ε i z)^2=1)
    (i : ι) (z : FourModel) (hz : z ∈ (C i).target) (T : FourForm (V i)) :
    star I C covers V g ε i z (star I C covers V g ε i z T) = T := by
  simp only [star, ContinuousLinearMap.smul_apply, map_smul, smul_smul]
  rw [←sq, hε i z hz, one_smul, positiveStar_involution I C covers V g i z hz]

def hodgeTwo (hε : ∀ i, ContDiffOn ℝ ∞ (ε i) ((C i).target))
    (hεsq : ∀ i z, z ∈ (C i).target → (ε i z)^2=1) : NativeHodgeTwoData (P037NativeAtlas.ofDiffeomorphicCover I C covers) V where
  star := star I C covers V g ε
  smooth := star_smooth I C covers V g ε hε
  involution := star_involution I C covers V g ε hεsq

end Cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CalibratedHodge

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CalibratedHodge.hodgeTwo
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CalibratedHodge.star_readback
