import P026GG34ActualMetricPort
import KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG37
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped BigOperators ContDiff Topology Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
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
private def e4 : Module.Basis (Fin 4) ℝ FourModel :=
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
private theorem inverseGramHodge_involutive {W : Type v}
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
private def fixedStar {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : Matrix (Fin 4) (Fin 4) ℝ)
    (ev : Fin 6 → FourForm W →L[ℝ] W) : FourForm W →L[ℝ] FourForm W :=
  Real.sqrt G.det • ∑ k : Fin 6, ∑ l : Fin 6,
    entry G k l • (insertWedge W k).comp (ev l)

private theorem fixedStar_coefficients {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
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

private theorem fixedStar_smooth {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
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

section CurrentSupplier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, FourModel →L[ℝ] FourModel →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (V : D7.native.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]


local notation "A" => D7.native
local notation "e" => selectedBasis x d n S hn D7
local notation "G" => (fun i z => SourcePositiveMetricGram.metricGram e (D8.metric.tensor i z))

private theorem selectedGram_exact (i : (A).Chart) (z : (A).Model) :
    P026Hodge.metricGram e (D8.metric.tensor i z) = G i z := by
  ext a b
  simp only [P026Hodge.metricGram, LinearMap.BilinForm.toMatrix_apply,
    SourcePositiveMetricGram.metricGram] <;> rfl

private def slot (i : (A).Chart) (l : Fin 6) :
    FourForm (V i) →L[ℝ] V i :=
  Geometry.GG37.alternatingEvaluation A V i ![e (pairFirst l),e (pairSecond l)]

/-- Exact full selected metric star, on the actual alternating fibre. -/
def selectedStar (i : (A).Chart) (z : (A).Model) :
    NativeAlternating (A).dimension 2 (V i) →L[ℝ] NativeAlternating (A).dimension 2 (V i) :=
  fixedStar (G i z) (slot x d n S hn D7 V i)

/-- Literal coefficient comparison with the verified original P026
inverse-Gram and exact selected Euclidean basis. -/
theorem selectedStar_coefficients (i : (A).Chart) (z : (A).Model)
    (T : NativeAlternating (A).dimension 2 (V i)) :
    actualTwoFormFrameCoefficient (selectedStar x d n S hn gcap D7 D8 V i z T) e =
      tensorHodgeCoefficients e (D8.metric.tensor i z) T := by
  unfold tensorHodgeCoefficients selectedStar
  rw [selectedGram_exact x d n S hn gcap D7 D8 i z]
  exact fixedStar_coefficients (G i z) (slot x d n S hn D7 V i) T (fun l => rfl)

theorem selectedStar_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (selectedStar x d n S hn gcap D7 D8 V i) ((A).domain i) := by
  have hdet : ContDiffOn ℝ ∞ (fun z => (G i z).det) ((A).domain i) :=
    Geometry.GG37.nativeGramDet_smooth A D8.metric i
  have hpos (z : (A).Model) (hz : z ∈ (A).domain i) : 0 < (G i z).det :=
    SourcePositiveMetricGram.metricGram_det_pos e (D8.metric.tensor i z)
      (D8.metric.symmetric i z hz) (D8.metric.positive i z hz)
  have hi (a b : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => (G i z)⁻¹ a b) ((A).domain i) :=
    Geometry.GG37.nativeInverseGramEntry_smooth A D8.metric i a b
  exact fixedStar_smooth (G i) ((A).domain i) (slot x d n S hn D7 V i) hdet hpos hi

/-- Actual inverse-Gram square law: only pointwise use of the same precise
positive metric frame, not any asserted smoothness of its arbitrary choice. -/
theorem selectedStar_involution (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (T : NativeAlternating (A).dimension 2 (V i)) :
    selectedStar x d n S hn gcap D7 D8 V i z
      (selectedStar x d n S hn gcap D7 D8 V i z T) = T := by
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    (e).toMatrix (fun k : Fin 4 => Geometry.GG37.nativeMetricFrame A D8.metric i z k)
  have h := Geometry.GG37.nativeMetricFrame_positive_Gram A D8.metric i z hz
  have hp : 0 < P.det := h.1
  have hG : P.transpose * (G i z) * P = 1 := h.2
  apply twoForm_eq_of_six_frame_values e
  intro k
  have hzero := selectedStar_coefficients x d n S hn gcap D7 D8 V i z T
  have hc := selectedStar_coefficients x d n S hn gcap D7 D8 V i z
    (selectedStar x d n S hn gcap D7 D8 V i z T)
  unfold tensorHodgeCoefficients at hc hzero
  simp only [selectedGram_exact x d n S hn gcap D7 D8 i z] at hc hzero
  rw [hzero, inverseGramHodge_involutive (G i z) P hp hG] at hc
  exact congrFun hc k

/-- Actual H on the unchanged native atlas and literal metric. -/
def selectedHodgeTwo : NativeHodgeTwoData A V where
  star := selectedStar x d n S hn gcap D7 D8 V
  smooth := selectedStar_smooth x d n S hn gcap D7 D8 V
  involution := selectedStar_involution x d n S hn gcap D7 D8 V

end CurrentSupplier
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
