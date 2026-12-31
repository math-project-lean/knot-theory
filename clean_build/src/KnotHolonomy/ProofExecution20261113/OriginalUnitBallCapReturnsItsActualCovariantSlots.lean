import KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapHasItsActualPaddedReturn

noncomputable section

open Set Function
open scoped _root_.Topology ContDiff BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapReturnsItsActualCovariantSlots

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E3 E atBoundary flatBasis)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V flatCollar extendedStrip)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap collar)
open OriginalUnitBallCapHasItsActualPaddedReturn (uncollar physicalCap actualFlatCut)

def ballDirection (i : Fin 4) : E4 := S4StereographicMetric.basis i

def flatComponent (j : Fin 4) (q : E) : ℝ :=
  Fin.cases q.1 (fun k : Fin 3 => q.2 k) j

def outwardCoeff (cap : Cap) (i m : Fin 4) (x : E4) : ℝ :=
  flatComponent m (fderiv ℝ (uncollar cap.1) x (ballDirection i))

def inwardCoeff (cap : Cap) (m i : Fin 4) (q : E) : ℝ :=
  (fderiv ℝ (flatCollar cap.1 cap.2) q (flatBasis m)) i

def returnValue (cap : Cap) (u : Fin 4 → E → V) (i : Fin 4) (x : E4) : V :=
  letI : Decidable (x ∈ physicalCap cap) := Classical.propDecidable _
  if x ∈ physicalCap cap then
    ∑ m : Fin 4, outwardCoeff cap i m x • u m (uncollar cap.1 x)
  else 0

def returnJet (cap : Cap) (u : Fin 4 → E → V) (J : Fin 4 → Fin 4 → E → V)
    (k i : Fin 4) (x : E4) : V :=
  letI : Decidable (x ∈ physicalCap cap) := Classical.propDecidable _
  if x ∈ physicalCap cap then
    ∑ m : Fin 4,
      (fderiv ℝ (outwardCoeff cap i m) x (ballDirection k) • u m (uncollar cap.1 x) +
      outwardCoeff cap i m x •
        (∑ l : Fin 4, outwardCoeff cap k l x • J l m (uncollar cap.1 x)))
  else 0

def forwardValue (cap : Cap) (u : Fin 4 → E4 → V) (m : Fin 4) (q : E) : V :=
  actualFlatCut cap q •
    (∑ i : Fin 4, inwardCoeff cap m i q • u i (flatCollar cap.1 cap.2 q))

def forwardJet (cap : Cap) (u : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (l m : Fin 4) (q : E) : V :=
  fderiv ℝ (actualFlatCut cap) q (flatBasis l) •
      (∑ i : Fin 4, inwardCoeff cap m i q • u i (flatCollar cap.1 cap.2 q)) +
    actualFlatCut cap q •
      (∑ i : Fin 4,
        (fderiv ℝ (inwardCoeff cap m i) q (flatBasis l) • u i (flatCollar cap.1 cap.2 q) +
        inwardCoeff cap m i q •
          (∑ k : Fin 4, inwardCoeff cap l k q • J k i (flatCollar cap.1 cap.2 q))))

def ExpectedActualSmoothCapSlotReturn : Prop :=
  ∀ (cap : Cap) (K : Set E) (u : Fin 4 → E → V) (J : Fin 4 → Fin 4 → E → V),
    IsCompact K → K ⊆ extendedStrip →
    (∀ m, ContDiff ℝ ∞ (u m) ∧ tsupport (u m) ⊆ K) →
    (∀ l m q, J l m q = fderiv ℝ (u m) q (flatBasis l)) →
    (∀ z : E3, u 0 (atBoundary z) = 0) →
    (∀ i,
      ContDiff ℝ ∞ (returnValue cap u i) ∧ HasCompactSupport (returnValue cap u i) ∧
      tsupport (returnValue cap u i) ⊆ flatCollar cap.1 cap.2 '' K) ∧
    (∀ k i x, fderiv ℝ (returnValue cap u i) x (ballDirection k) = returnJet cap u J k i x) ∧
    ∀ x ∈ Metric.sphere (0 : E4) 1, (∑ i : Fin 4, x i • returnValue cap u i x) = 0

def ExpectedSameActualCutSlotsCancelInverse : Prop :=
  ∀ (cap : Cap) (a : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    (∀ i x, returnValue cap (forwardValue cap a) i x = collar cap x • a i x) ∧
    ∀ k i x,
      returnJet cap (forwardValue cap a) (forwardJet cap a J) k i x =
        fderiv ℝ (collar cap) x (ballDirection k) • a i x + collar cap x • J k i x


open Filter
open OriginalUnitBallCapHasItsActualPaddedReturn (ExpectedActualInverseCollar ExpectedActualSupportedFlatCut)

private def ballCoordinate (i : Fin 4) : E4 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private def flatCoordinate (j : Fin 4) : E →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ E3)
    (fun k : Fin 3 => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k).comp
      (ContinuousLinearMap.snd ℝ ℝ E3)) j

private theorem flat_coordinate_apply (j : Fin 4) (q : E) :
    flatCoordinate j q = flatComponent j q := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [flatCoordinate, flatComponent]
  · simp [flatCoordinate, flatComponent, PiLp.proj_apply]

private theorem ball_basis_expansion (x : E4) :
    (∑ i : Fin 4, x i • ballDirection i) = x := by
  simpa only [ballDirection, S4StereographicMetric.basis, ← EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x

private theorem flat_basis_expansion (q : E) :
    (∑ m : Fin 4, flatComponent m q • flatBasis m) = q := by
  have h₃ : (∑ k : Fin 3, q.2 k • EuclideanSpace.basisFun (Fin 3) ℝ k) = q.2 := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr q.2
  have hTangential :
      (∑ k : Fin 3, q.2 k • ((0 : ℝ), WithLp.toLp 2 (Pi.single k (1 : ℝ)))) =
        ((0 : ℝ), q.2) := by
    have h := congrArg (ContinuousLinearMap.inr ℝ ℝ E3) h₃
    simpa only [map_sum, map_smul, ContinuousLinearMap.inr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, PiLp.single] using h
  rw [Fin.sum_univ_succ]
  simp only [flatComponent, flatBasis, Fin.cases_zero, Fin.cases_succ]
  rw [hTangential]
  apply Prod.ext <;> simp

private theorem ball_linear_expansion {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : E4 →L[ℝ] W) (x : E4) :
    T x = ∑ i : Fin 4, x i • T (ballDirection i) := by
  calc
    T x = T (∑ i : Fin 4, x i • ballDirection i) := congrArg T (ball_basis_expansion x).symm
    _ = _ := by simp only [map_sum, map_smul]

private theorem flat_linear_expansion {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : E →L[ℝ] W) (q : E) :
    T q = ∑ m : Fin 4, flatComponent m q • T (flatBasis m) := by
  calc
    T q = T (∑ m : Fin 4, flatComponent m q • flatBasis m) :=
      congrArg T (flat_basis_expansion q).symm
    _ = _ := by simp only [map_sum, map_smul]

private def ballCovector (v : Fin 4 → V) : E4 →L[ℝ] V :=
  ∑ i : Fin 4, (ballCoordinate i).smulRight (v i)

private def flatCovector (v : Fin 4 → V) : E →L[ℝ] V :=
  ∑ m : Fin 4, (flatCoordinate m).smulRight (v m)

private theorem ball_covector_apply (v : Fin 4 → V) (x : E4) :
    ballCovector v x = ∑ i : Fin 4, x i • v i := by
  simp only [ballCovector, sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

private theorem flat_covector_apply (v : Fin 4 → V) (q : E) :
    flatCovector v q = ∑ m : Fin 4, flatComponent m q • v m := by
  simp only [flatCovector, sum_apply, ContinuousLinearMap.smulRight_apply, flat_coordinate_apply]

private theorem ball_covector_direction (v : Fin 4 → V) (i : Fin 4) :
    ballCovector v (ballDirection i) = v i := by
  have hi : ballDirection i = EuclideanSpace.single i 1 := by
    simp only [ballDirection, S4StereographicMetric.basis, ← EuclideanSpace.basisFun_apply]
  rw [ball_covector_apply, hi]
  simp

private theorem flat_covector_radial (v : Fin 4 → V) (r : ℝ) :
    flatCovector v (r, 0) = r • v 0 := by
  rw [flat_covector_apply, Fin.sum_univ_succ]
  simp [flatComponent]

private theorem outward_coeff_smooth (cap : Cap) (i m : Fin 4)
    (hOpen : IsOpen (physicalCap cap)) (hR : ContDiffOn ℝ ∞ (uncollar cap.1) (physicalCap cap)) :
    ContDiffOn ℝ ∞ (outwardCoeff cap i m) (physicalCap cap) := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (uncollar cap.1)) (physicalCap cap) :=
    hR.fderiv_of_isOpen hOpen (by simp)
  have hEval := hD.clm_apply (contDiffOn_const (c := ballDirection i))
  have h := (flatCoordinate m).contDiff.comp_contDiffOn hEval
  change ContDiffOn ℝ ∞
    (fun x => flatCoordinate m (fderiv ℝ (uncollar cap.1) x (ballDirection i))) (physicalCap cap) at h
  change ContDiffOn ℝ ∞
    (fun x => flatComponent m (fderiv ℝ (uncollar cap.1) x (ballDirection i))) (physicalCap cap)
  simpa only [flat_coordinate_apply] using h

private theorem inward_coeff_smooth (cap : Cap) (m i : Fin 4)
    (hOpen : IsOpen extendedStrip)
    (hF : ContDiffOn ℝ ∞ (flatCollar cap.1 cap.2) extendedStrip) :
    ContDiffOn ℝ ∞ (inwardCoeff cap m i) extendedStrip := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (flatCollar cap.1 cap.2)) extendedStrip :=
    hF.fderiv_of_isOpen hOpen (by simp)
  have hEval := hD.clm_apply (contDiffOn_const (c := flatBasis m))
  exact (ballCoordinate i).contDiff.comp_contDiffOn hEval

set_option backward.isDefEq.respectTransparency false in
private theorem weighted_composition_derivative {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : Fin 4 → X → ℝ) (u : Fin 4 → Y → V) (R : X → Y) (x v : X)
    (hw : ∀ m, DifferentiableAt ℝ (w m) x)
    (hu : ∀ m, DifferentiableAt ℝ (u m) (R x)) (hR : DifferentiableAt ℝ R x) :
    fderiv ℝ (fun z => ∑ m : Fin 4, w m z • u m (R z)) x v =
      ∑ m : Fin 4, (fderiv ℝ (w m) x v • u m (R x) +
        w m x • fderiv ℝ (u m) (R x) (fderiv ℝ R x v)) := by
  have hcomp (m : Fin 4) : DifferentiableAt ℝ (u m ∘ R) x := (hu m).comp x hR
  let _ : NormedSpace ℝ V := inferInstance
  have hterm (m : Fin 4) : DifferentiableAt ℝ (fun z => w m z • u m (R z)) x :=
    DifferentiableAt.smul (𝕜' := ℝ) (hw m) (hcomp m)
  rw [fderiv_fun_sum (fun m _ => hterm m), sum_apply]
  apply Finset.sum_congr rfl
  intro m hm
  change fderiv ℝ (fun z => w m z • (u m ∘ R) z) x v = _
  rw [fderiv_fun_smul (𝕜' := ℝ) (c := w m) (f := u m ∘ R) (hw m) (hcomp m),
    fderiv_comp x (hu m) hR]
  exact add_comm _ _

private theorem return_jet_in_cap (cap : Cap) (u : Fin 4 → E → V)
    (J : Fin 4 → Fin 4 → E → V) (k i : Fin 4) {x : E4} (hx : x ∈ physicalCap cap)
    (hOpen : IsOpen (physicalCap cap)) (hR : ContDiffOn ℝ ∞ (uncollar cap.1) (physicalCap cap))
    (hu : ∀ m, DifferentiableAt ℝ (u m) (uncollar cap.1 x))
    (hJ : ∀ l m, J l m (uncollar cap.1 x) =
      fderiv ℝ (u m) (uncollar cap.1 x) (flatBasis l)) :
    fderiv ℝ (returnValue cap u i) x (ballDirection k) = returnJet cap u J k i x := by
  have hN := hOpen.mem_nhds hx
  have he : returnValue cap u i =ᶠ[nhds x]
      fun y => ∑ m : Fin 4, outwardCoeff cap i m y • u m (uncollar cap.1 y) := by
    filter_upwards [hN] with y hy
    simp only [returnValue, ite_eq_left hy]
  rw [he.fderiv_eq, weighted_composition_derivative (outwardCoeff cap i) u (uncollar cap.1)]
  · simp only [returnJet, ite_eq_left hx]
    apply Finset.sum_congr rfl
    intro m hm
    rw [flat_linear_expansion (fderiv ℝ (u m) (uncollar cap.1 x))
      (fderiv ℝ (uncollar cap.1) x (ballDirection k))]
    simp only [outwardCoeff, hJ]
  · exact fun m => ((outward_coeff_smooth cap i m hOpen hR).contDiffAt hN).differentiableAt (by simp)
  · exact hu
  · exact (hR.contDiffAt hN).differentiableAt (by simp)

private theorem forward_slot_smooth_at (cap : Cap) (u : Fin 4 → E4 → V)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (m : Fin 4)
    (hχ : ContDiff ℝ ∞ (actualFlatCut cap)) (hOpen : IsOpen extendedStrip)
    (hF : ContDiffOn ℝ ∞ (flatCollar cap.1 cap.2) extendedStrip)
    {q : E} (hq : q ∈ extendedStrip) : ContDiffAt ℝ ∞ (forwardValue cap u m) q := by
  have hN := hOpen.mem_nhds hq
  have hSum : ContDiffAt ℝ ∞
      (fun z => ∑ i : Fin 4, inwardCoeff cap m i z • u i (flatCollar cap.1 cap.2 z)) q :=
    ContDiffAt.sum fun i _ => ((inward_coeff_smooth cap m i hOpen hF).contDiffAt hN).smul
      ((hu i).contDiffAt.comp q (hF.contDiffAt hN))
  exact hχ.contDiffAt.smul hSum

set_option backward.isDefEq.respectTransparency false in
private theorem forward_jet_at (cap : Cap) (u : Fin 4 → E4 → V)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (l m : Fin 4)
    (hχ : ContDiff ℝ ∞ (actualFlatCut cap)) (hOpen : IsOpen extendedStrip)
    (hF : ContDiffOn ℝ ∞ (flatCollar cap.1 cap.2) extendedStrip)
    {q : E} (hq : q ∈ extendedStrip) :
    fderiv ℝ (forwardValue cap u m) q (flatBasis l) =
      forwardJet cap u (fun k i x => fderiv ℝ (u i) x (ballDirection k)) l m q := by
  let R := flatCollar cap.1 cap.2
  let w := inwardCoeff cap m
  have hN := hOpen.mem_nhds hq
  have hf : DifferentiableAt ℝ R q := (hF.contDiffAt hN).differentiableAt (by simp)
  have hw : ∀ i, DifferentiableAt ℝ (w i) q := fun i =>
    ((inward_coeff_smooth cap m i hOpen hF).contDiffAt hN).differentiableAt (by simp)
  have hd : ∀ i, DifferentiableAt ℝ (u i) (R q) := fun i =>
    (hu i).differentiable (by simp) (R q)
  let _ : NormedSpace ℝ V := inferInstance
  have hsum : DifferentiableAt ℝ (fun z => ∑ i : Fin 4, w i z • u i (R z)) q :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.smul (𝕜' := ℝ) (hw i) ((hd i).comp q hf)
  change fderiv ℝ (fun z => actualFlatCut cap z • ∑ i : Fin 4, w i z • u i (R z)) q
    (flatBasis l) = _
  rw [fderiv_fun_smul (𝕜' := ℝ) (hχ.differentiable (by simp) q) hsum]
  simp only [add_apply, smul_apply]
  rw [add_comm, weighted_composition_derivative w u R q (flatBasis l) hw hd hf]
  simp only [forwardJet]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [ball_linear_expansion (fderiv ℝ (u i) (R q)) (fderiv ℝ R q (flatBasis l))]
  rfl

private theorem eventually_zero_off_support {X Y : Type*} [TopologicalSpace X] [Zero Y]
    (f : X → Y) {x : X} (hx : x ∉ tsupport f) :
    f =ᶠ[nhds x] fun _ => 0 := by
  have hN := (isClosed_tsupport f).isOpen_compl.mem_nhds (show x ∈ (tsupport f)ᶜ from hx)
  filter_upwards [hN] with y hy
  exact notMem_support.mp fun h => hy (subset_closure h)

private theorem smooth_cap_return_impl
    (hCharts : ExpectedActualInverseCollar) : ExpectedActualSmoothCapSlotReturn := by
  intro cap K u J hK hKS hu hJ hNormal
  obtain ⟨hOpen, _, hF, hR, hInto, _, _, hUndo, hRadial, _, _⟩ := hCharts cap
  let F := flatCollar cap.1 cap.2
  let R := uncollar cap.1
  have hImage : IsCompact (F '' K) := hK.image_of_continuousOn (hF.continuousOn.mono hKS)
  have hImageCap : F '' K ⊆ physicalCap cap := by
    rintro x ⟨q, hq, rfl⟩
    exact hInto (hKS hq)
  have hs (i : Fin 4) : tsupport (returnValue cap u i) ⊆ F '' K := by
    apply closure_minimal _ hImage.isClosed
    intro x hx
    by_contra hNot
    have hz : returnValue cap u i x = 0 := by
      by_cases hCap : x ∈ physicalCap cap
      · have hRx : R x ∉ K := fun h => hNot ⟨R x, h, hUndo hCap⟩
        simp only [returnValue, ite_eq_left hCap]
        apply Finset.sum_eq_zero
        intro m hm
        have hZero : u m (R x) = 0 := notMem_support.mp fun h => hRx ((hu m).2 (subset_closure h))
        exact smul_eq_zero_of_right _ hZero
      · simp only [returnValue, ite_eq_right hCap]
    exact hx hz
  refine ⟨fun i => ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
      hImage.of_isClosed_subset (isClosed_tsupport _) (hs i), hs i⟩, ?_, ?_⟩
  · by_cases hx : x ∈ physicalCap cap
    · have hN := hOpen.mem_nhds hx
      have hSum : ContDiffAt ℝ ∞
          (fun y => ∑ m : Fin 4, outwardCoeff cap i m y • u m (R y)) x :=
        ContDiffAt.sum fun m _ => ((outward_coeff_smooth cap i m hOpen hR).contDiffAt hN).smul
          ((hu m).1.contDiffAt.comp x (hR.contDiffAt hN))
      apply hSum.congr_of_eventuallyEq
      filter_upwards [hN] with y hy
      simp only [returnValue, ite_eq_left hy, R]
    · have he := eventually_zero_off_support (returnValue cap u i) (fun h => hx (hImageCap (hs i h)))
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro k i x
    by_cases hx : x ∈ physicalCap cap
    · exact return_jet_in_cap cap u J k i hx hOpen hR
        (fun m => (hu m).1.differentiable (by simp) (R x)) (fun l m => hJ l m (R x))
    · have he := eventually_zero_off_support (returnValue cap u i) (fun h => hx (hImageCap (hs i h)))
      simp only [he.fderiv_eq, fderiv_const_apply, returnJet, ite_eq_right hx, zero_apply]
  · intro x hx
    by_cases hCap : x ∈ physicalCap cap
    · have hUnit : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
      have hFace : R x = atBoundary (R x).2 := by
        apply Prod.ext
        · change 1 - ‖x‖ = 0
          rw [hUnit, sub_self]
        · rfl
      let T := flatCovector (fun m => u m (R x))
      have heval (i : Fin 4) :
          returnValue cap u i x = (T.comp (fderiv ℝ R x)) (ballDirection i) := by
        simp only [returnValue, ite_eq_left hCap, ContinuousLinearMap.comp_apply,
          T, flat_covector_apply, outwardCoeff, R]
      simp only [heval]
      rw [← ball_linear_expansion (T.comp (fderiv ℝ R x)) x, ContinuousLinearMap.comp_apply,
        hRadial x hCap]
      change flatCovector (fun m => u m (R x)) (-‖x‖, 0) = 0
      rw [flat_covector_radial, hFace, hNormal, smul_zero]
    · simp only [returnValue, ite_eq_right hCap, smul_zero, Finset.sum_const_zero]

private theorem forward_then_return_value (cap : Cap) (a : Fin 4 → E4 → V)
    (hCharts : ExpectedActualInverseCollar) (hCuts : ExpectedActualSupportedFlatCut)
    (hSupport : tsupport (collar cap) ⊆ physicalCap cap) (i : Fin 4) (x : E4) :
    returnValue cap (forwardValue cap a) i x = collar cap x • a i x := by
  by_cases hx : x ∈ physicalCap cap
  · obtain ⟨_, _, _, _, _, _, _, hUndo, _, _, hD⟩ := hCharts cap
    let F := flatCollar cap.1 cap.2
    let R := uncollar cap.1
    let q := R x
    have hFx : F q = x := hUndo hx
    have hχ : actualFlatCut cap q = collar cap x := (hCuts.2.2.2.1 cap).2.2.2 hx
    let v := ballCovector (fun j => a j x)
    let L : E →L[ℝ] V := collar cap x • (v.comp (fderiv ℝ F q))
    have heval (m : Fin 4) : forwardValue cap a m q = L (flatBasis m) := by
      simp only [forwardValue, hχ, show flatCollar cap.1 cap.2 q = x from hFx, L,
        smul_apply, ContinuousLinearMap.comp_apply, v, ball_covector_apply, inwardCoeff, F]
    simp only [returnValue, ite_eq_left hx, show uncollar cap.1 x = q from rfl, heval, outwardCoeff]
    rw [← flat_linear_expansion L (fderiv ℝ R x (ballDirection i))]
    change collar cap x • v (((fderiv ℝ F q).comp (fderiv ℝ R x)) (ballDirection i)) = _
    rw [hD x hx, ContinuousLinearMap.id_apply]
    exact congrArg (fun z : V => collar cap x • z) (ball_covector_direction _ i)
  · have hZero : collar cap x = 0 := notMem_support.mp fun h => hx (hSupport (subset_closure h))
    simp only [returnValue, ite_eq_right hx, hZero, zero_smul]

private theorem cut_slots_cancel_impl
    (hCharts : ExpectedActualInverseCollar) (hCuts : ExpectedActualSupportedFlatCut) :
    ExpectedSameActualCutSlotsCancelInverse := by
  intro cap a J
  have hPartition :=
    OriginalUnitBallHasItsActualInteriorAndCapPartition.the_original_unit_ball_has_its_actual_interior_and_cap_partition
  have hSupport : tsupport (collar cap) ⊆ physicalCap cap :=
    fun _ hx => hPartition.2.2.2.2.2.1 cap _ hx
  have hCollar : ContDiff ℝ ∞ (collar cap) := (hPartition.1 (some cap)).1
  have hValue := forward_then_return_value cap a hCharts hCuts hSupport
  refine ⟨hValue, fun k i x => ?_⟩
  by_cases hx : x ∈ physicalCap cap
  · obtain ⟨hOpen, hStrip, hF, hR, _, hInto, _, hUndo, _, _, _⟩ := hCharts cap
    let F := flatCollar cap.1 cap.2
    let R := uncollar cap.1
    let q := R x
    have hq : q ∈ extendedStrip := hInto hx
    have hFx : F q = x := hUndo hx
    have hχ := (hCuts.2.2.2.1 cap).1
    let T (i : Fin 4) := ballCovector (fun k => J k i x)
    let A (i : Fin 4) (y : E4) : V := a i x + T i (y - x)
    have hA (i : Fin 4) : ContDiff ℝ ∞ (A i) :=
      contDiff_const.add ((T i).contDiff.comp (contDiff_id.sub contDiff_const))
    have hAvalue (i : Fin 4) : A i x = a i x := by simp [A]
    let JA (k i : Fin 4) (y : E4) := fderiv ℝ (A i) y (ballDirection k)
    have hAjet (k i : Fin 4) : JA k i x = J k i x := by
      change fderiv ℝ (fun y => a i x + T i (y - x)) x (ballDirection k) = J k i x
      rw [fderiv_const_add]
      have hDer : fderiv ℝ (fun y => T i (y - x)) x = T i := by
        simp only [map_sub, fderiv_sub_const, ContinuousLinearMap.fderiv]
      rw [hDer]
      exact ball_covector_direction _ k
    have hForwardValue (m : Fin 4) : forwardValue cap a m q = forwardValue cap A m q := by
      simp only [forwardValue, show flatCollar cap.1 cap.2 q = x from hFx, hAvalue]
    have hForwardJet (l m : Fin 4) : forwardJet cap a J l m q = forwardJet cap A JA l m q := by
      simp only [forwardJet, show flatCollar cap.1 cap.2 q = x from hFx, hAvalue, hAjet]
    have hJet :=
      return_jet_in_cap cap (forwardValue cap A) (forwardJet cap A JA) k i hx hOpen hR
        (fun m => (forward_slot_smooth_at cap A hA m hχ hStrip hF hq).differentiableAt (by simp))
        (fun l m => (forward_jet_at cap A hA l m hχ hStrip hF hq).symm)
    have hEq :
        returnJet cap (forwardValue cap a) (forwardJet cap a J) k i x =
          returnJet cap (forwardValue cap A) (forwardJet cap A JA) k i x := by
      simp only [returnJet, ite_eq_left hx, show uncollar cap.1 x = q from rfl, hForwardValue, hForwardJet]
    rw [hEq, ← hJet]
    have he : returnValue cap (forwardValue cap A) i =ᶠ[nhds x] fun y => collar cap y • A i y :=
      Filter.Eventually.of_forall (forward_then_return_value cap A hCharts hCuts hSupport i)
    rw [he.fderiv_eq, fderiv_fun_smul (𝕜' := ℝ)
      (hCollar.differentiable (by simp) x) ((hA i).differentiable (by simp) x)]
    change collar cap x • JA k i x + fderiv ℝ (collar cap) x (ballDirection k) • A i x = _
    rw [hAjet, hAvalue, add_comm]
  · have hZero : collar cap x = 0 := notMem_support.mp fun h => hx (hSupport (subset_closure h))
    have he := eventually_zero_off_support (collar cap) (fun h => hx (hSupport h))
    simp only [returnJet, ite_eq_right hx, hZero, he.fderiv_eq, fderiv_const_apply,
      zero_apply, zero_smul, add_zero]

theorem the_same_smooth_cap_returns_its_actual_covariant_slots :
    ExpectedActualSmoothCapSlotReturn :=
  smooth_cap_return_impl
    OriginalUnitBallCapHasItsActualPaddedReturn.the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction

theorem the_actual_forward_and_return_cut_slots_cancel_on_the_same_ball :
    ExpectedSameActualCutSlotsCancelInverse :=
  cut_slots_cancel_impl
    OriginalUnitBallCapHasItsActualPaddedReturn.the_same_ball_cap_has_its_actual_smooth_inverse_and_normal_direction
    OriginalUnitBallCapHasItsActualPaddedReturn.the_same_partition_cap_has_its_flat_cut_and_padded_support

#print axioms the_same_smooth_cap_returns_its_actual_covariant_slots
#print axioms the_actual_forward_and_return_cut_slots_cancel_on_the_same_ball

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapReturnsItsActualCovariantSlots
