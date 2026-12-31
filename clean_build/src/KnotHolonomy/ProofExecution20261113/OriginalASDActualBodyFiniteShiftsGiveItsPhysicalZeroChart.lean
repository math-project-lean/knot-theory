import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeWeightedDifferentialHasItsActualKernelCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Set Function Filter
open scoped BigOperators InnerProductSpace ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyFiniteShiftsGiveItsPhysicalZeroChart

universe u v w z

set_option linter.unusedVariables false in
/-- The finite body shift `J = E ∘ L` splits the original Banach body space `BD` into
`ker (ell ∘ B) × C` and gives a two-sided bounded block inverse for `(w, e) ↦ Q w + B (J e)`. -/
theorem the_same_finite_body_shift_has_its_actual_two_sided_block_inverse :
  ∀ (X : Type u) (Y : Type v) (BD : Type w) (P : Type z)
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup BD] [NormedSpace ℝ BD] [CompleteSpace BD]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  (c : ℕ),
  let C := EuclideanSpace ℝ (Fin c)
  ∀ (Q : X →L[ℝ] Y) (B : BD →L[ℝ] Y) (ell : Y →L[ℝ] C)
    (S : C →L[ℝ] Y) (R : Y →L[ℝ] X) (E : P →L[ℝ] BD) (L : C →L[ℝ] P),
    let W := Q.kerᗮ
    let K0 := Q.ker
    let J := E.comp L
    let read := ell.comp B
    let Pperp := read.ker
    ell.comp Q = 0 → ell.comp S = ContinuousLinearMap.id ℝ C →
    Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell →
    (∀ y, R y ∈ W) → read.comp J = ContinuousLinearMap.id ℝ C →
    ∃ (pCoord : BD ≃L[ℝ] (Pperp × C)) (block : (W × C) ≃L[ℝ] Y),
      (∀ p : BD, ((pCoord p).1 : BD) = p - J (read p) ∧ (pCoord p).2 = read p) ∧
      (∀ p : Pperp × C, pCoord.symm p = (p.1 : BD) + J p.2) ∧
      (∀ de : W × C, block de = Q (de.1 : X) + B (J de.2)) ∧
      (∀ y : Y, ((block.symm y).1 : X) = R (y - B (J (ell y))) ∧
        (block.symm y).2 = ell y) := by
  intro X Y BD P _ _ _ _ _ _ _ _ _ _ _ c C Q B ell S R E L W _ J read Pperp
    hEllQ _ hQR hRW hReadJ
  have hReadJ_apply : ∀ e : C, read (J e) = e := fun e => DFunLike.congr_fun hReadJ e
  have hEllQ_apply : ∀ x : X, ell (Q x) = 0 := fun x => DFunLike.congr_fun hEllQ x
  have hQR_apply : ∀ y : Y, Q (R y) = y - S (ell y) := fun y => DFunLike.congr_fun hQR y

  -- Right-inverse coordinate split on the original Banach body space BD.
  let kerProj : BD →L[ℝ] BD := ContinuousLinearMap.id ℝ BD - J.comp read
  have hKerMem : ∀ p : BD, kerProj p ∈ Pperp := by
    intro p
    change read (p - J (read p)) = 0
    rw [map_sub, hReadJ_apply (read p), sub_self]
  let pToFun : BD →L[ℝ] (Pperp × C) := (kerProj.codRestrict Pperp hKerMem).prod read
  let pInvFun : (Pperp × C) →L[ℝ] BD :=
    Pperp.subtypeL.comp (ContinuousLinearMap.fst ℝ Pperp C) +
      J.comp (ContinuousLinearMap.snd ℝ Pperp C)
  have hpLeft : Function.LeftInverse pInvFun pToFun := by
    intro p
    change (p - J (read p)) + J (read p) = p
    exact sub_add_cancel p (J (read p))
  have hpRight : Function.RightInverse pInvFun pToFun := by
    rintro ⟨k, e⟩
    apply Prod.ext
    · apply Subtype.ext
      change ((k : BD) + J e) - J (read ((k : BD) + J e)) = (k : BD)
      have hk : read (k : BD) = 0 := k.2
      rw [map_add, hk, zero_add, hReadJ_apply e, add_sub_cancel_right]
    · change read ((k : BD) + J e) = e
      have hk : read (k : BD) = 0 := k.2
      rw [map_add, hk, zero_add, hReadJ_apply e]
  let pCoord : BD ≃L[ℝ] (Pperp × C) :=
    { toLinearEquiv :=
        { toFun := pToFun
          map_add' := pToFun.map_add
          map_smul' := pToFun.map_smul
          invFun := pInvFun
          left_inv := hpLeft
          right_inv := hpRight }
      continuous_toFun := pToFun.continuous
      continuous_invFun := pInvFun.continuous }

  -- Two-sided bounded block inverse on W × C ≃L[ℝ] Y.
  let blockToFun : (W × C) →L[ℝ] Y :=
    (Q.comp W.subtypeL).comp (ContinuousLinearMap.fst ℝ W C) +
      (B.comp J).comp (ContinuousLinearMap.snd ℝ W C)
  let R_W : Y →L[ℝ] W := R.codRestrict W hRW
  let corr : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - (B.comp J).comp ell
  let blockInvFun : Y →L[ℝ] (W × C) := (R_W.comp corr).prod ell
  have hBlockRight : Function.RightInverse blockInvFun blockToFun := by
    intro y
    let b : Y := B (J (ell y))
    have hEllB : ell b = ell y := hReadJ_apply (ell y)
    have hEllDiff : ell (y - b) = 0 := by
      rw [map_sub, hEllB, sub_self]
    have hQDiff : Q (R (y - b)) = y - b := by
      rw [hQR_apply (y - b), hEllDiff, map_zero, sub_zero]
    change Q (R (y - b)) + b = y
    rw [hQDiff, sub_add_cancel]
  have hBlockLeft : Function.LeftInverse blockInvFun blockToFun := by
    rintro ⟨w, e⟩
    let y : Y := Q (w : X) + B (J e)
    have hEllY : ell y = e := by
      change ell (Q (w : X) + B (J e)) = e
      rw [map_add, hEllQ_apply (w : X), zero_add]
      exact hReadJ_apply e
    apply Prod.ext
    · apply Subtype.ext
      change R (y - B (J (ell y))) = (w : X)
      rw [hEllY]
      have hSub : y - B (J e) = Q (w : X) := add_sub_cancel_right (Q (w : X)) (B (J e))
      rw [hSub]
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      have hMemW : R (Q (w : X)) - (w : X) ∈ W := W.sub_mem (hRW (Q (w : X))) w.2
      have hMemKer : R (Q (w : X)) - (w : X) ∈ Q.ker := by
        change Q (R (Q (w : X)) - (w : X)) = 0
        rw [map_sub, hQR_apply (Q (w : X)), hEllQ_apply (w : X), map_zero, sub_zero, sub_self]
      exact (Q.ker.mem_orthogonal _).mp hMemW _ hMemKer
    · exact hEllY
  let block : (W × C) ≃L[ℝ] Y :=
    { toLinearEquiv :=
        { toFun := blockToFun
          map_add' := blockToFun.map_add
          map_smul' := blockToFun.map_smul
          invFun := blockInvFun
          left_inv := hBlockLeft
          right_inv := hBlockRight }
      continuous_toFun := blockToFun.continuous
      continuous_invFun := blockInvFun.continuous }

  exact ⟨pCoord, block, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- In the original Banach body space `BD`, the finite shift `J = E ∘ L` combines with the full
physical kernel `K0 = ker Q` and `Pperp = ker (ell ∘ B)` to produce a local C² inverse-function
zero chart and unique free-coordinate parameterization of nearby solutions. -/
theorem the_original_body_finite_shifts_give_the_actual_physical_zero_chart :
  ∀ (X : Type u) (Y : Type v) (BD : Type w) (P : Type z)
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup BD] [NormedSpace ℝ BD] [CompleteSpace BD]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  (c : ℕ),
  let C := EuclideanSpace ℝ (Fin c)
  ∀ (Q : X →L[ℝ] Y) (B : BD →L[ℝ] Y) (ell : Y →L[ℝ] C)
    (S : C →L[ℝ] Y) (R : Y →L[ℝ] X) (E : P →L[ℝ] BD) (L : C →L[ℝ] P),
    let W := Q.kerᗮ
    let K0 := Q.ker
    let J := E.comp L
    let read := ell.comp B
    let Pperp := read.ker
    ell.comp Q = 0 → ell.comp S = ContinuousLinearMap.id ℝ C →
    Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell →
    (∀ y, R y ∈ W) → read.comp J = ContinuousLinearMap.id ℝ C →
    ∀ (F : X × BD → Y) (x0 : X) (p0 : BD),
      ContDiff ℝ 2 F → F (x0, p0) = 0 →
      HasFDerivAt F ((Q.comp (ContinuousLinearMap.fst ℝ X BD)) +
        (B.comp (ContinuousLinearMap.snd ℝ X BD))) (x0, p0) →
      let Vars := (W × C) × (K0 × Pperp)
      let free := fun z : Vars => z.2
      let value := fun z : Vars =>
        F (x0 + (z.1.1 : X) + (z.2.1 : X), p0 + J z.1.2 + (z.2.2 : BD))
      ∃ (pCoord : BD ≃L[ℝ] (Pperp × C)) (block : (W × C) ≃L[ℝ] Y),
        (∀ p : BD, ((pCoord p).1 : BD) = p - J (read p) ∧ (pCoord p).2 = read p) ∧
        (∀ p : Pperp × C, pCoord.symm p = (p.1 : BD) + J p.2) ∧
        (∀ de : W × C, block de = Q (de.1 : X) + B (J de.2)) ∧
        (∀ y : Y, ((block.symm y).1 : X) = R (y - B (J (ell y))) ∧
          (block.symm y).2 = ell y) ∧
        ∃ chart : OpenPartialHomeomorph Vars ((K0 × Pperp) × Y),
          0 ∈ chart.source ∧ (0, 0) ∈ chart.target ∧ chart 0 = (0, 0) ∧
          (∀ z ∈ chart.source, chart z = (free z, value z)) ∧
          ContDiffOn ℝ 2 chart chart.source ∧ ContDiffOn ℝ 2 chart.symm chart.target ∧
          let freeDomain : Set (K0 × Pperp) := { p | (p, (0 : Y)) ∈ chart.target }
          let zeroSolution := fun p : K0 × Pperp => chart.symm (p, (0 : Y))
          IsOpen freeDomain ∧ 0 ∈ freeDomain ∧ zeroSolution 0 = 0 ∧
          ContDiffOn ℝ 2 zeroSolution freeDomain ∧
          (∀ p ∈ freeDomain, zeroSolution p ∈ chart.source ∧ free (zeroSolution p) = p ∧
            value (zeroSolution p) = 0) ∧
          (∀ z ∈ chart.source, value z = 0 ↔
            ∃! p : K0 × Pperp, p ∈ freeDomain ∧ zeroSolution p = z) := by
  intro X Y BD P _ _ _ _ _ _ _ _ _ _ _ c C Q B ell S R E L W K0 J read Pperp
    hEllQ hEllS hQR hRW hReadJ F x0 p0 hFSmooth hFZero hFDeriv Vars free value
  obtain ⟨pCoord, block, hpCoord, hpCoordSymm, hBlock, hBlockSymm⟩ :=
    the_same_finite_body_shift_has_its_actual_two_sided_block_inverse
      X Y BD P c Q B ell S R E L hEllQ hEllS hQR hRW hReadJ

  have : CompleteSpace K0 := Q.isClosed_ker.completeSpace_coe
  have : CompleteSpace Pperp := read.isClosed_ker.completeSpace_coe

  -- Affine embedding from Vars into X × BD and smoothness/derivative of Φ = (free, value).
  let fstVars : Vars →L[ℝ] (W × C) := ContinuousLinearMap.fst ℝ (W × C) (K0 × Pperp)
  let sndVars : Vars →L[ℝ] (K0 × Pperp) := ContinuousLinearMap.snd ℝ (W × C) (K0 × Pperp)
  let embedX : Vars →L[ℝ] X :=
    (W.subtypeL.comp (ContinuousLinearMap.fst ℝ W C)).comp fstVars +
      (K0.subtypeL.comp (ContinuousLinearMap.fst ℝ K0 Pperp)).comp sndVars
  let embedBD : Vars →L[ℝ] BD :=
    (J.comp (ContinuousLinearMap.snd ℝ W C)).comp fstVars +
      (Pperp.subtypeL.comp (ContinuousLinearMap.snd ℝ K0 Pperp)).comp sndVars
  let embed : Vars →L[ℝ] (X × BD) := embedX.prod embedBD
  let affine : Vars → X × BD := fun z => (x0, p0) + embed z
  have hValueEq : value = F ∘ affine := by
    funext z
    dsimp only [value, Function.comp_apply, affine, embed, embedX, embedBD, fstVars, sndVars]
    congr 1
    exact Prod.ext (add_assoc x0 (z.1.1 : X) (z.2.1 : X))
      (add_assoc p0 (J z.1.2) (z.2.2 : BD))
  have hAffineZero : affine 0 = (x0, p0) := by
    simp only [affine, map_zero, add_zero]
  have hAffineSmooth : ContDiff ℝ 2 affine := contDiff_const.add embed.contDiff
  have hAffineDeriv : HasFDerivAt affine embed 0 := embed.hasFDerivAt.const_add (x0, p0)
  have hValueSmooth : ContDiff ℝ 2 value := by
    rw [hValueEq]
    exact hFSmooth.comp hAffineSmooth
  let Φ : Vars → (K0 × Pperp) × Y := fun z => (free z, value z)
  have hΦSmooth : ContDiff ℝ 2 Φ := sndVars.contDiff.prodMk hValueSmooth
  have hΦZero : Φ 0 = (0, 0) := by
    change ((0 : K0 × Pperp), value 0) = (0, 0)
    rw [hValueEq, Function.comp_apply, hAffineZero, hFZero]

  -- Triangular linear equivalence D = fderiv Φ 0 : Vars ≃L[ℝ] (K0 × Pperp) × Y.
  let Bperp : (K0 × Pperp) →L[ℝ] Y :=
    (B.comp Pperp.subtypeL).comp (ContinuousLinearMap.snd ℝ K0 Pperp)
  let dVal : Vars →L[ℝ] Y :=
    block.toContinuousLinearMap.comp fstVars + Bperp.comp sndVars
  have hValueDeriv : HasFDerivAt value dVal 0 := by
    have hChain : HasFDerivAt (F ∘ affine)
        (((Q.comp (ContinuousLinearMap.fst ℝ X BD)) +
          (B.comp (ContinuousLinearMap.snd ℝ X BD))).comp embed) 0 := by
      have hFAt : HasFDerivAt F ((Q.comp (ContinuousLinearMap.fst ℝ X BD)) +
          (B.comp (ContinuousLinearMap.snd ℝ X BD))) (affine 0) := by
        rwa [hAffineZero]
      exact hFAt.comp 0 hAffineDeriv
    have hLinEq :
        ((Q.comp (ContinuousLinearMap.fst ℝ X BD)) +
          (B.comp (ContinuousLinearMap.snd ℝ X BD))).comp embed = dVal := by
      apply ContinuousLinearMap.ext
      rintro ⟨⟨w, e⟩, ⟨k, p⟩⟩
      change Q ((w : X) + (k : X)) + B (J e + (p : BD)) = block (w, e) + B (p : BD)
      have hk : Q (k : X) = 0 := k.2
      rw [map_add, hk, add_zero, map_add, hBlock (w, e), add_assoc]
    rw [hValueEq, ← hLinEq]
    exact hChain

  let dToFun : Vars →L[ℝ] ((K0 × Pperp) × Y) := sndVars.prod dVal
  let fstOut : ((K0 × Pperp) × Y) →L[ℝ] (K0 × Pperp) :=
    ContinuousLinearMap.fst ℝ (K0 × Pperp) Y
  let sndOut : ((K0 × Pperp) × Y) →L[ℝ] Y :=
    ContinuousLinearMap.snd ℝ (K0 × Pperp) Y
  let dInvFun : ((K0 × Pperp) × Y) →L[ℝ] Vars :=
    (block.symm.toContinuousLinearMap.comp (sndOut - Bperp.comp fstOut)).prod fstOut
  have hdLeft : Function.LeftInverse dInvFun dToFun := by
    rintro ⟨de, kp⟩
    apply Prod.ext
    · change block.symm ((block de + Bperp kp) - Bperp kp) = de
      rw [add_sub_cancel_right]
      exact block.symm_apply_apply de
    · rfl
  have hdRight : Function.RightInverse dInvFun dToFun := by
    rintro ⟨kp, y⟩
    apply Prod.ext
    · rfl
    · change block (block.symm (y - Bperp kp)) + Bperp kp = y
      rw [block.apply_symm_apply, sub_add_cancel]
  let D : Vars ≃L[ℝ] ((K0 × Pperp) × Y) :=
    { toLinearEquiv :=
        { toFun := dToFun
          map_add' := dToFun.map_add
          map_smul' := dToFun.map_smul
          invFun := dInvFun
          left_inv := hdLeft
          right_inv := hdRight }
      continuous_toFun := dToFun.continuous
      continuous_invFun := dInvFun.continuous }

  have hΦDeriv0 : HasFDerivAt Φ (D : Vars →L[ℝ] ((K0 × Pperp) × Y)) 0 :=
    sndVars.hasFDerivAt.prodMk hValueDeriv

  -- Apply the C² inverse function theorem and restrict to the open invertible neighborhood.
  have hTwoNeZero : (2 : ℕ∞ω) ≠ 0 := by norm_num
  have hΦAt0 : ContDiffAt ℝ 2 Φ 0 := hΦSmooth.contDiffAt
  let e₀ : OpenPartialHomeomorph Vars ((K0 × Pperp) × Y) :=
    hΦAt0.toOpenPartialHomeomorph Φ hΦDeriv0 hTwoNeZero
  have he₀Coe : (e₀ : Vars → (K0 × Pperp) × Y) = Φ :=
    hΦAt0.toOpenPartialHomeomorph_coe hΦDeriv0 hTwoNeZero
  have h0e₀ : (0 : Vars) ∈ e₀.source :=
    hΦAt0.mem_toOpenPartialHomeomorph_source hΦDeriv0 hTwoNeZero

  have hFDerivCont : Continuous (fderiv ℝ Φ) := hΦSmooth.continuous_fderiv hTwoNeZero
  have hInv0 : (fderiv ℝ Φ 0).IsInvertible := ⟨D, hΦDeriv0.fderiv.symm⟩
  have hInvNhds : { z : Vars | (fderiv ℝ Φ z).IsInvertible } ∈ 𝓝 (0 : Vars) :=
    hFDerivCont.continuousAt.tendsto.eventually hInv0.eventually_nhds
  obtain ⟨O, hOSub, hOOpen, h0O⟩ := mem_nhds_iff.mp hInvNhds

  let chart : OpenPartialHomeomorph Vars ((K0 × Pperp) × Y) := e₀.restrOpen O hOOpen
  have hChartSource : chart.source = e₀.source ∩ O := e₀.restrOpen_source O hOOpen
  have h0Source : (0 : Vars) ∈ chart.source := by
    rw [hChartSource]
    exact ⟨h0e₀, h0O⟩
  have hChartEq : ∀ z ∈ chart.source, chart z = (free z, value z) := by
    intro z _
    change e₀ z = Φ z
    rw [he₀Coe]
  have hChart0 : chart 0 = (0, 0) := by
    rw [hChartEq 0 h0Source]
    exact hΦZero
  have h0Target : ((0 : K0 × Pperp), (0 : Y)) ∈ chart.target := by
    rw [← hChart0]
    exact chart.map_source h0Source
  have hChartSmooth : ContDiffOn ℝ 2 chart chart.source :=
    hΦSmooth.contDiffOn.congr hChartEq

  have hSymmSmooth : ContDiffOn ℝ 2 chart.symm chart.target := by
    intro y hy
    let z : Vars := chart.symm y
    have hzSource : z ∈ chart.source := chart.map_target hy
    have hChartZ : chart z = y := chart.right_inv hy
    have hΦZ : Φ z = y := by
      dsimp only [Φ]
      rw [← hChartEq z hzSource]
      exact hChartZ
    have hzO : z ∈ O := by
      rw [hChartSource] at hzSource
      exact hzSource.2
    obtain ⟨A, hA⟩ := hOSub hzO
    have hΦAtZ : ContDiffAt ℝ 2 Φ z := hΦSmooth.contDiffAt
    have hΦDerivZ : HasFDerivAt Φ (A : Vars →L[ℝ] ((K0 × Pperp) × Y)) z := by
      rw [hA]
      exact (hΦSmooth.differentiable hTwoNeZero z).hasFDerivAt
    have hΦStrictZ : HasStrictFDerivAt Φ (A : Vars →L[ℝ] ((K0 × Pperp) × Y)) z :=
      hΦAtZ.hasStrictFDerivAt hTwoNeZero |>.congr_fderiv hΦDerivZ.fderiv
    let g : ((K0 × Pperp) × Y) → Vars := hΦAtZ.localInverse hΦDerivZ hTwoNeZero
    have hgSmooth : ContDiffAt ℝ 2 g (Φ z) := hΦAtZ.to_localInverse hΦDerivZ hTwoNeZero
    have hgEqLocal : g = hΦStrictZ.localInverse Φ A z := rfl
    have hgAtY : g (Φ z) = z := by
      rw [hgEqLocal]
      exact hΦStrictZ.localInverse_apply_image
    have hgCont : ContinuousAt g (Φ z) := hgSmooth.continuousAt
    have hgInSource : ∀ᶠ w in 𝓝 (Φ z), g w ∈ chart.source :=
      hgCont.tendsto (by simpa only [hgAtY] using chart.open_source.mem_nhds hzSource)
    have hgRightInv : ∀ᶠ w in 𝓝 (Φ z), Φ (g w) = w := by
      rw [hgEqLocal]
      exact hΦStrictZ.eventually_right_inverse
    have hSymmEq : chart.symm =ᶠ[𝓝 (Φ z)] g := by
      filter_upwards [hgInSource, hgRightInv] with w hwSource hwRight
      calc
        chart.symm w = chart.symm (Φ (g w)) := by rw [hwRight]
        _ = chart.symm (chart (g w)) := by rw [hChartEq (g w) hwSource]
        _ = g w := chart.left_inv hwSource
    have hSymmAtY : ContDiffAt ℝ 2 chart.symm y := by
      rw [← hΦZ]
      exact hgSmooth.congr_of_eventuallyEq hSymmEq
    exact hSymmAtY.contDiffWithinAt

  -- Slice along y = 0 to obtain the free-coordinate zero parameterization.
  let freeDomain : Set (K0 × Pperp) := { p | (p, (0 : Y)) ∈ chart.target }
  let inl : (K0 × Pperp) →L[ℝ] ((K0 × Pperp) × Y) :=
    ContinuousLinearMap.inl ℝ (K0 × Pperp) Y
  let zeroSolution : (K0 × Pperp) → Vars := fun p => chart.symm (p, (0 : Y))
  have hFreeOpen : IsOpen freeDomain := chart.open_target.preimage inl.continuous
  have h0Free : (0 : K0 × Pperp) ∈ freeDomain := h0Target
  have hZeroSol0 : zeroSolution 0 = 0 := by
    change chart.symm ((0 : K0 × Pperp), (0 : Y)) = 0
    rw [← hChart0]
    exact chart.left_inv h0Source
  have hZeroSolSmooth : ContDiffOn ℝ 2 zeroSolution freeDomain :=
    hSymmSmooth.comp inl.contDiff.contDiffOn (fun p hp => hp)
  have hZeroSolProps : ∀ p ∈ freeDomain, zeroSolution p ∈ chart.source ∧
      free (zeroSolution p) = p ∧ value (zeroSolution p) = 0 := by
    intro p hp
    have hMem : zeroSolution p ∈ chart.source := chart.map_target hp
    have hPair : (free (zeroSolution p), value (zeroSolution p)) = (p, (0 : Y)) := by
      rw [← hChartEq (zeroSolution p) hMem]
      exact chart.right_inv hp
    exact ⟨hMem, congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩
  have hZeroIff : ∀ z ∈ chart.source, value z = 0 ↔
      ∃! p : K0 × Pperp, p ∈ freeDomain ∧ zeroSolution p = z := by
    intro z hz
    constructor
    · intro hvz
      refine ⟨free z, ⟨?_, ?_⟩, ?_⟩
      · change (free z, (0 : Y)) ∈ chart.target
        rw [← hvz, ← hChartEq z hz]
        exact chart.map_source hz
      · change chart.symm (free z, (0 : Y)) = z
        rw [← hvz, ← hChartEq z hz]
        exact chart.left_inv hz
      · rintro p' ⟨hp'Mem, hp'Eq⟩
        have hFreeEq := (hZeroSolProps p' hp'Mem).2.1
        rw [hp'Eq] at hFreeEq
        exact hFreeEq.symm
    · rintro ⟨p, ⟨hpMem, hpz⟩, _⟩
      rw [← hpz]
      exact (hZeroSolProps p hpMem).2.2

  exact ⟨pCoord, block, hpCoord, hpCoordSymm, hBlock, hBlockSymm, chart,
    h0Source, h0Target, hChart0, hChartEq, hChartSmooth, hSymmSmooth,
    hFreeOpen, h0Free, hZeroSol0, hZeroSolSmooth, hZeroSolProps, hZeroIff⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyFiniteShiftsGiveItsPhysicalZeroChart
