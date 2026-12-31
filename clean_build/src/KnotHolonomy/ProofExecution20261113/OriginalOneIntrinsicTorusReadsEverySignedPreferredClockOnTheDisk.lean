import KnotHolonomy.ProofExecution20261113.OriginalTheWholePreferredTubeHasOneRegularPeriodicCover
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryLocalTorusDetectsItsActualSecondVariation
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarAngularPullback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 750000
set_option maxRecDepth 12000

open Set Function Manifold Bundle MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry ManifoldConnections SphereIntegration
open ReferenceConnection FlatCorrespondence SingularAnalysis.FixedCone
open KnotHolonomy.ProofExecution20261113
open OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open HolonomyPerturbation SingularAnalysis.NormalCone
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open OriginalTheWholePreferredTubeHasOneRegularPeriodicCover
open OriginalBoundaryLocalTorusDetectsItsActualSecondVariation
open OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalOneIntrinsicTorusReadsEverySignedPreferredClockOnTheDisk

local notation "RI" => 𝓘(ℝ, ℝ)
local notation "LI" => 𝓘(ℝ, CollarLogCoordinates)
local notation "Hcartan" => KnotHolonomy.Analysis.SU2AngularConnection.H

/-- A fixed z shifts only the radius and initial normal angle. -/
private def strand (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ) : CollarLogCoordinates :=
  (2 * Real.pi * s, (a + z.re, ((k : ℝ) * (2 * Real.pi)) * s + z.im))

private def velocity (k : ℤ) : CollarLogCoordinates :=
  (2 * Real.pi, (0, (k : ℝ) * (2 * Real.pi)))

private def actualCurve (K : Representative) (k : ℤ) (a : ℝ) (z : ℂ) : ℝ → Complement K :=
  collarComplementCover K ∘ strand k a z

private theorem center (K : Representative) (k : ℤ) (a : ℝ) :
    actualCurve K k a 0 = outwardClock K k a := by
  have h : strand k a 0 = outwardClockLift k a := by
    funext s
    simp only [strand, outwardClockLift, Complex.zero_re, Complex.zero_im, add_zero]
  rw [actualCurve, h]
  rfl

private theorem strand_smooth (k : ℤ) (a : ℝ) (z : ℂ) :
    ContMDiff RI LI ∞ (strand k a z) :=
  ((contDiff_const.mul contDiff_id).prodMk
    (contDiff_const.prodMk ((contDiff_const.mul contDiff_id).add contDiff_const))).contMDiff

private theorem strand_derivative (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (strand k a z) (velocity k) s :=
  (hasDerivAt_const_mul (2 * Real.pi)).prodMk
    ((hasDerivAt_const s (a + z.re)).prodMk
      ((hasDerivAt_const_mul ((k : ℝ) * (2 * Real.pi))).add_const z.im))

private theorem strand_tangent (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ) :
    realCurveTangent LI (strand k a z) s =
      (NormedSpace.fromTangentSpace (strand k a z s)).symm (velocity k) := by
  unfold realCurveTangent
  rw [mfderiv_eq_fderiv]
  change (NormedSpace.fromTangentSpace (strand k a z s)).symm
    (fderiv ℝ (strand k a z) s (1 : ℝ)) = _
  rw [fderiv_apply_one_eq_deriv, (strand_derivative k a z s).deriv]

private theorem actual_tangent (K : Representative) (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ) :
    realCurveTangent (𝓡 3) (actualCurve K k a z) s =
      mfderiv LI (𝓡 3) (collarComplementCover K) (strand k a z s)
        (realCurveTangent LI (strand k a z) s) := by
  exact mfderiv_comp_apply s
    ((collarComplementCover_contMDiff K).mdifferentiableAt (by simp))
    ((strand_smooth k a z).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace s).symm 1)

/-- Pair the base point and its vector before comparing the two tangent
vectors, so neither side relies on a choice of tangent trivialization. -/
private theorem tangent_pair (K : Representative) (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ) :
    (⟨actualCurve K k a z s, realCurveTangent (𝓡 3) (actualCurve K k a z) s⟩ :
        TangentBundle (𝓡 3) (Complement K)) =
      ⟨collarComplementCover K (strand k a z s),
        mfderiv LI (𝓡 3) (collarComplementCover K) (strand k a z s)
          ((NormedSpace.fromTangentSpace (strand k a z s)).symm (velocity k))⟩ := by
  rw [actual_tangent, strand_tangent]
  rfl

private theorem actual_rotation (K : Representative) (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ) :
    (actualCurve K k a z s : S3) =
      tubeMap K (sourcePeriodClock s,
        outwardClockRadius K (a + z.re) •
          circleCoordinates ((sourcePeriodClock s) ^ k * Circle.exp z.im)) := by
  change (collarComplementCover K (strand k a z s) : S3) = _
  rw [collarComplementCover_coe]
  change tubeMap K (sourcePeriodClock s,
    polarPoint (outwardClockRadius K (a + z.re),
      ((k : ℝ) * (2 * Real.pi)) * s + z.im)) = _
  have hangle : ((k : ℝ) * (2 * Real.pi)) * s = k • (2 * Real.pi * s) := by
    rw [zsmul_eq_mul, mul_assoc]
  simp only [polarPoint, hangle, Circle.exp_add, Circle.exp_zsmul, sourcePeriodClock, circlePoint]

private theorem native_radius (K : Representative) (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ) :
    ‖(collarInnerSource K (strand k a z s)).val.2‖ = outwardClockRadius K (a + z.re) :=
  collarLogPolar_normal_norm (collarRadialReparam (innerRadius K) (strand k a z s))

private theorem angular_speed (K : Representative) (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ) :
    let w := strand k a z s
    let u := realCurveTangent LI (strand k a z) s
    sourceAngularForm (collarInnerPolar (innerRadius K) w)
      (mfderiv LI sourceModel (collarInnerPolar (innerRadius K)) w u) =
        (k : ℝ) * (2 * Real.pi) := by
  intro w u
  dsimp only [u]
  rw [strand_tangent]
  exact sourceAngularForm_collarInnerPolar (innerRadius K) w (velocity k)

private theorem base_speed (K : Representative) (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ) :
    let w := strand k a z s
    let u := realCurveTangent LI (strand k a z) s
    (mfderiv LI sourceModel (collarInnerPolar (innerRadius K)) w u).1 =
      realCurveTangent (𝓡 1) sourcePeriodClock s := by
  intro w u
  have h1 := mfderiv_comp_apply s
    ((collarInnerPolar_contMDiff (innerRadius K) w).mdifferentiableAt (by simp))
    ((strand_smooth k a z).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace s).symm 1)
  have h2 := mfderiv_comp_apply s
    (mdifferentiableAt_fst (I := 𝓡 1) (I' := 𝓘(ℝ, E2))
      (x := collarInnerPolar (innerRadius K) w))
    (((collarInnerPolar_contMDiff (innerRadius K)).comp (strand_smooth k a z)).mdifferentiableAt
      (by simp))
    ((NormedSpace.fromTangentSpace s).symm 1)
  change mfderiv RI (𝓡 1) sourcePeriodClock s ((NormedSpace.fromTangentSpace s).symm 1) =
    mfderiv sourceModel (𝓡 1) Prod.fst (collarInnerPolar (innerRadius K) w)
      (mfderiv RI sourceModel (collarInnerPolar (innerRadius K) ∘ strand k a z) s
        ((NormedSpace.fromTangentSpace s).symm 1)) at h2
  rw [h1, mfderiv_fst] at h2
  exact h2.symm

private theorem native_speed (K : Representative) (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ) :
    let w := strand k a z s
    let u := realCurveTangent LI (strand k a z) s
    let x := collarInnerSource K w
    let v := mfderiv LI sourceModel (collarInnerSource K) w u
    nativeTubeSourceDerivativeEquiv K x v =
      mfderiv LI sourceModel (collarInnerPolar (innerRadius K)) w u := by
  intro w u x v
  rw [nativeTubeSourceDerivativeEquiv_apply]
  have hin : MDifferentiableAt sourceModel sourceModel
      (fun y : nativeTubeSourceOpen K => (y : Source)) x :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  exact (mfderiv_comp_apply w hin
    ((collarInnerSource_contMDiff K).mdifferentiableAt (by simp)) u).symm

private theorem native_coefficient (K : Representative) (k : ℤ) (a : ℝ) (z : ℂ) (s : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) :
    let w := strand k a z s
    let u := realCurveTangent LI (strand k a z) s
    let x := collarInnerSource K w
    let v := mfderiv LI sourceModel (collarInnerSource K) w u
    curveCoefficient (𝓡 3) A (actualCurve K k a z) s =
      nativeTubeMatrixPullback K A x v := by
  intro w u x v
  have h := mfderiv_comp_apply w
    ((nativeTubeParam_contMDiff K).mdifferentiableAt (by simp))
    ((collarInnerSource_contMDiff K).mdifferentiableAt (by simp)) u
  exact congrArg (A (nativeTubeParam K x)) ((actual_tangent K k a z s).trans h)

/-- Keep the complete matrix before taking either transport or a real
period. In particular the longitudinal covector is evaluated at its true
positive base velocity. -/
private theorem signed_matrix (K : Representative) (k : ℤ) (a : ℝ) (z : ℂ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (outFreq R : ℝ)
    (β : CircleForm) (hc : NativeCollarNormalForm K A outFreq β R)
    (hr : outwardClockRadius K (a + z.re) < R) (s : ℝ) :
    curveCoefficient (𝓡 3) A (actualCurve K k a z) s =
      (β (sourcePeriodClock s) (realCurveTangent (𝓡 1) sourcePeriodClock s) -
        outFreq * ((k : ℝ) * (2 * Real.pi))) • Hcartan := by
  let w := strand k a z s
  let u := realCurveTangent LI (strand k a z) s
  let x := collarInnerSource K w
  let v := mfderiv LI sourceModel (collarInnerSource K) w u
  have hx : ‖x.val.2‖ < R := (native_radius K k a z s).trans_lt hr
  have h := native_coefficient K k a z s A
  change curveCoefficient (𝓡 3) A (actualCurve K k a z) s =
    nativeTubeMatrixPullback K A x v at h
  rw [h, hc x hx v, native_speed K k a z s, base_speed K k a z s]
  have hu : sourceAngularForm (x : Source)
      (mfderiv LI sourceModel (collarInnerPolar (innerRadius K)) w u) =
        (k : ℝ) * (2 * Real.pi) := angular_speed K k a z s
  rw [hu, ← add_smul]
  change (-outFreq * ((k : ℝ) * (2 * Real.pi)) +
    β (sourcePeriodClock s) (realCurveTangent (𝓡 1) sourcePeriodClock s)) • Hcartan = _
  rw [neg_mul, add_comm, ← sub_eq_add_neg]

private theorem same_endpoint {B C : MatrixTimePath} (hB : ∀ t, B t ∈ su2)
    (hC : ∀ t, C t ∈ su2) (e : B = C) :
    nonflatMatrixHolonomy B hB = nonflatMatrixHolonomy C hC := by
  cases e
  rfl

private theorem same_slot (K : Representative) (G : IntrinsicGenerator K)
    (i : Fin G.arity) (A : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (h₀ : ‖(0 : ℂ)‖ ≤ 1)
    (he : ∀ s, curveCoefficient (𝓡 3) A.val (G.tori.curve i z) s =
      curveCoefficient (𝓡 3) A.val (G.tori.curve i 0) s) :
    intrinsicHolonomyTuple G A z hz i = intrinsicHolonomyTuple G A 0 h₀ i := by
  have e : curveCoefficientPath (𝓡 3) A.val A.2.2
      (G.tori.curve i z) (G.tori.curve_smooth i z hz) =
      curveCoefficientPath (𝓡 3) A.val A.2.2
        (G.tori.curve i 0) (G.tori.curve_smooth i 0 h₀) := by
    apply ContinuousMap.ext
    intro s
    exact he s
  exact same_endpoint _ _ e

private theorem read_real_period (K : Representative) (k : ℤ) (a : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (γ : ℝ → Complement K)
    (he : ∀ s, curveCoefficient (𝓡 3) A γ s =
      curveCoefficient (𝓡 3) A (outwardClock K k a) s) :
    (∫ s in (0 : ℝ)..1, (curveCoefficient (𝓡 3) A γ s 0 0).im) =
      outwardRealPeriod K k a A := by
  unfold outwardRealPeriod
  apply intervalIntegral.integral_congr
  intro s _
  exact congrArg (fun B : Matrix2 => (B 0 0).im) (he s)

/-- One intrinsic generator works on the entire disk, including its
boundary. Its only slot has a prescribed physical winding. A form written
in the given collar normal form has the same full coefficient at every z,
so both the signed integral and the actual SU(2) endpoint agree with the
central clock. -/
theorem one_intrinsic_torus_reads_every_signed_preferred_clock_on_the_disk :
  ∀ (K : Representative) (k : ℤ) (ε : ℝ), 0 < ε →
  ∃ (a : ℝ) (T : IntrinsicTori K 1),
    let G := traceDiskTorus T actualConstantNormalizedDiskForm
    let i : Fin G.arity := (0 : Fin 1)
    let W : ℂ → ℝ → CollarLogCoordinates := fun z s =>
      (2 * Real.pi * s, (a + z.re, ((k : ℝ) * (2 * Real.pi)) * s + z.im))
    let V : CollarLogCoordinates := (2 * Real.pi, (0, (k : ℝ) * (2 * Real.pi)))
    T.eta = 1 ∧
    G.tori.curve i 0 = outwardClock K k a ∧
    outwardClockRadius K a < ε ∧
    outwardClockRadius K (a + 1) < ε ∧
    (∀ U : Fin G.arity → SU2,
      G.class_function.scalar U = (Matrix.trace (U i : Matrix2)).re) ∧
    ∀ (z : ℂ) (hz : ‖z‖ ≤ 1),
      let γ := G.tori.curve i z
      γ = collarComplementCover K ∘ W z ∧
      0 < outwardClockRadius K (a + z.re) ∧
      outwardClockRadius K (a + z.re) ≤ outwardClockRadius K (a + 1) ∧
      (∀ s : ℝ,
        γ s ∈ puncturedTube K ∧
        ‖(tubeInverse K (γ s)).2‖ = outwardClockRadius K (a + z.re) ∧
        (γ s : S3) = tubeMap K (sourcePeriodClock s,
          outwardClockRadius K (a + z.re) •
            circleCoordinates ((sourcePeriodClock s) ^ k * Circle.exp z.im)) ∧
        HasDerivAt (W z) V s ∧
        (⟨γ s, realCurveTangent (𝓡 3) γ s⟩ : TangentBundle (𝓡 3) (Complement K)) =
          ⟨collarComplementCover K (W z s),
            mfderiv 𝓘(ℝ, CollarLogCoordinates) (𝓡 3) (collarComplementCover K) (W z s)
              ((NormedSpace.fromTangentSpace (W z s)).symm V)⟩ ∧
        (let y := collarInnerPolar (innerRadius K) (W z s)
         let v := mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel
           (collarInnerPolar (innerRadius K)) (W z s)
           (realCurveTangent 𝓘(ℝ, CollarLogCoordinates) (W z) s)
         v.1 = realCurveTangent (𝓡 1) sourcePeriodClock s ∧
         sourceAngularForm y v = (k : ℝ) * (2 * Real.pi))) ∧
      (∀ (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (outFreq R : ℝ) (β : CircleForm),
        ε ≤ R → NativeCollarNormalForm K A outFreq β R →
          (∀ s : ℝ, curveCoefficient (𝓡 3) A γ s =
            (β (sourcePeriodClock s) (realCurveTangent (𝓡 1) sourcePeriodClock s) -
              outFreq * ((k : ℝ) * (2 * Real.pi))) • KnotHolonomy.Analysis.SU2AngularConnection.H) ∧
          (∀ s : ℝ, curveCoefficient (𝓡 3) A γ s =
            curveCoefficient (𝓡 3) A (outwardClock K k a) s) ∧
          (∫ s in (0 : ℝ)..1, (curveCoefficient (𝓡 3) A γ s 0 0).im) =
            outwardRealPeriod K k a A) ∧
      ∀ (A : SmoothConnection K) (outFreq R : ℝ) (β : CircleForm),
        ε ≤ R → NativeCollarNormalForm K A.val outFreq β R →
          intrinsicHolonomyTuple G A z hz i =
            intrinsicHolonomyTuple G A 0 (by simp) i := by
  intro K k ε hε
  obtain ⟨a, h⟩ := the_whole_preferred_tube_has_one_regular_periodic_cover K k ε hε
  let L : ℝ × ℂ → CollarLogCoordinates := fun p => strand k a p.2 p.1
  let q := collarComplementCover K ∘ L
  obtain ⟨_, _, hq, hp, hi, hn, ha, hr⟩ := h
  let T : IntrinsicTori K 1 := {
    q := fun _ => q
    smooth_at := fun _ t z _ => hq (t, z)
    periodic := fun _ t z _ => hp t z
    immersion := fun _ t z _ => hi (t, z)
    eta := 1
    eta_pos := zero_lt_one
    common_base_arc := fun _ _ _ _ _ _ => rfl
  }
  refine ⟨a, T, ?_⟩
  intro G i W V
  have hz₀ : ‖(0 : ℂ)‖ ≤ 1 := by simp
  have ha₀ : outwardClockRadius K a < ε := by
    simpa only [Complex.zero_re, add_zero] using (hr 0 hz₀).2.trans_lt ha
  have hc : G.tori.curve i 0 = outwardClock K k a := center K k a
  refine ⟨rfl, hc, ha₀, ha, fun _ => rfl, ?_⟩
  intro z hz γ
  obtain ⟨hzpos, hzle⟩ := hr z hz
  have hzlt := hzle.trans_lt ha
  have matrix (A : TangentMatrixForm (𝓡 3) (M := Complement K))
      (outFreq R : ℝ) (β : CircleForm) (he : ε ≤ R) (hnf : NativeCollarNormalForm K A outFreq β R) :
      ∀ s : ℝ, curveCoefficient (𝓡 3) A γ s =
        (β (sourcePeriodClock s) (realCurveTangent (𝓡 1) sourcePeriodClock s) -
          outFreq * ((k : ℝ) * (2 * Real.pi))) • Hcartan :=
    signed_matrix K k a z A outFreq R β hnf (hzlt.trans_le he)
  have compare (A : TangentMatrixForm (𝓡 3) (M := Complement K))
      (outFreq R : ℝ) (β : CircleForm) (he : ε ≤ R) (hnf : NativeCollarNormalForm K A outFreq β R) :
      ∀ s : ℝ, curveCoefficient (𝓡 3) A γ s =
        curveCoefficient (𝓡 3) A (outwardClock K k a) s := by
    have hzero : outwardClockRadius K (a + (0 : ℂ).re) < R :=
      ((hr 0 hz₀).2.trans_lt ha).trans_le he
    intro s
    rw [← center K k a]
    exact (matrix A outFreq R β he hnf s).trans (signed_matrix K k a 0 A outFreq R β hnf hzero s).symm
  refine ⟨rfl, hzpos, hzle, ?_, ?_, ?_⟩
  · intro s
    exact ⟨(hn (s, z)).1, (hn (s, z)).2, actual_rotation K k a z s,
      strand_derivative k a z s, tangent_pair K k a z s,
      base_speed K k a z s, angular_speed K k a z s⟩
  · intro A outFreq R β he hnf
    have hcmp := compare A outFreq R β he hnf
    exact ⟨matrix A outFreq R β he hnf, hcmp, read_real_period K k a A γ hcmp⟩
  · intro A outFreq R β he hnf
    apply same_slot K G i A z hz hz₀
    intro s
    rw [hc]
    exact compare A.val outFreq R β he hnf s

private theorem checkedExpected :
  ∀ (K : Representative) (k : ℤ) (ε : ℝ), 0 < ε →
  ∃ (a : ℝ) (T : IntrinsicTori K 1),
    let G := traceDiskTorus T actualConstantNormalizedDiskForm
    let i : Fin G.arity := (0 : Fin 1)
    let W : ℂ → ℝ → CollarLogCoordinates := fun z s =>
      (2 * Real.pi * s, (a + z.re, ((k : ℝ) * (2 * Real.pi)) * s + z.im))
    let V : CollarLogCoordinates := (2 * Real.pi, (0, (k : ℝ) * (2 * Real.pi)))
    T.eta = 1 ∧
    G.tori.curve i 0 = outwardClock K k a ∧
    outwardClockRadius K a < ε ∧
    outwardClockRadius K (a + 1) < ε ∧
    (∀ U : Fin G.arity → SU2,
      G.class_function.scalar U = (Matrix.trace (U i : Matrix2)).re) ∧
    ∀ (z : ℂ) (hz : ‖z‖ ≤ 1),
      let γ := G.tori.curve i z
      γ = collarComplementCover K ∘ W z ∧
      0 < outwardClockRadius K (a + z.re) ∧
      outwardClockRadius K (a + z.re) ≤ outwardClockRadius K (a + 1) ∧
      (∀ s : ℝ,
        γ s ∈ puncturedTube K ∧
        ‖(tubeInverse K (γ s)).2‖ = outwardClockRadius K (a + z.re) ∧
        (γ s : S3) = tubeMap K (sourcePeriodClock s,
          outwardClockRadius K (a + z.re) •
            circleCoordinates ((sourcePeriodClock s) ^ k * Circle.exp z.im)) ∧
        HasDerivAt (W z) V s ∧
        (⟨γ s, realCurveTangent (𝓡 3) γ s⟩ : TangentBundle (𝓡 3) (Complement K)) =
          ⟨collarComplementCover K (W z s),
            mfderiv 𝓘(ℝ, CollarLogCoordinates) (𝓡 3) (collarComplementCover K) (W z s)
              ((NormedSpace.fromTangentSpace (W z s)).symm V)⟩ ∧
        (let y := collarInnerPolar (innerRadius K) (W z s)
         let v := mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel
           (collarInnerPolar (innerRadius K)) (W z s)
           (realCurveTangent 𝓘(ℝ, CollarLogCoordinates) (W z) s)
         v.1 = realCurveTangent (𝓡 1) sourcePeriodClock s ∧
         sourceAngularForm y v = (k : ℝ) * (2 * Real.pi))) ∧
      (∀ (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (outFreq R : ℝ) (β : CircleForm),
        ε ≤ R → NativeCollarNormalForm K A outFreq β R →
          (∀ s : ℝ, curveCoefficient (𝓡 3) A γ s =
            (β (sourcePeriodClock s) (realCurveTangent (𝓡 1) sourcePeriodClock s) -
              outFreq * ((k : ℝ) * (2 * Real.pi))) • KnotHolonomy.Analysis.SU2AngularConnection.H) ∧
          (∀ s : ℝ, curveCoefficient (𝓡 3) A γ s =
            curveCoefficient (𝓡 3) A (outwardClock K k a) s) ∧
          (∫ s in (0 : ℝ)..1, (curveCoefficient (𝓡 3) A γ s 0 0).im) =
            outwardRealPeriod K k a A) ∧
      ∀ (A : SmoothConnection K) (outFreq R : ℝ) (β : CircleForm),
        ε ≤ R → NativeCollarNormalForm K A.val outFreq β R →
          intrinsicHolonomyTuple G A z hz i =
            intrinsicHolonomyTuple G A 0 (by simp) i := one_intrinsic_torus_reads_every_signed_preferred_clock_on_the_disk

end KnotHolonomy.ProofExecution20261113.OriginalOneIntrinsicTorusReadsEverySignedPreferredClockOnTheDisk
