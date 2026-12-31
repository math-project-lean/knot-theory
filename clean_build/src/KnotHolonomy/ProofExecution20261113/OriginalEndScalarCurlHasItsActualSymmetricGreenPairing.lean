import KnotHolonomy.Dots.Development.SphereIntegration.ConeCurlGreenIntegral
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormCurlIsItsActualChartDerivative
import KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndScalarCurlHasItsActualSymmetricGreenPairing

def ExpectedWholeB2366 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let read0 := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : E)
    let J := fun (a : F) (q : P) (i j : Fin 3) =>
      CovariantSobolev.jetAt ℝ g D (T a) 1 q ![e q i,e q j]
    let rot := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (![J a q 1 2-J a q 2 1,J a q 2 0-J a q 0 2,
        J a q 0 1-J a q 1 0] : Fin 3 → ℝ) : E)
    ∀ a b : F, CovariantSobolev.SmoothTensor ℝ (T a) → CovariantSobolev.SmoothTensor ℝ (T b) →
      (∀ i : Fin 3, HasCompactSupport (fun q : P => a q (e q i))) →
      Integrable (fun q => ⟪read0 a q,rot b q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪read0 b q,rot a q⟫_ℝ) μ ∧
      (∫ q, ⟪read0 a q,rot b q⟫_ℝ ∂μ) = (∫ q, ⟪read0 b q,rot a q⟫_ℝ ∂μ)

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CovariantSobolev
open scoped Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev ScalarForm (K : Representative) :=
  (q : Complement K) → TangentSpace (𝓡 3) q →L[ℝ] ℝ

private def rankOne (K : Representative) (a : ScalarForm K) :
    CovariantSobolev.Tensor (n := 3) (V := Bundle.Trivial (Complement K) ℝ) 1 :=
  fun q => ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ 0 (a q)

private def scalarJet (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (q : Complement K) (u v : TangentSpace (𝓡 3) q) : ℝ :=
  CovariantSobolev.jetAt ℝ (BoundaryConeMetric.metric K (n : ℝ) hn)
    (trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ) (rankOne K a) 1 q ![u,v]

private def carrier : HilbertSU2 := WithLp.toLp 2 ((1 : ℝ), (0 : ℂ))

private theorem carrier_ne_zero : carrier ≠ 0 := by
  intro h
  have h₁ := congrArg (fun z : HilbertSU2 => (WithLp.ofLp z).1) h
  exact one_ne_zero h₁

private def coefficientLift : ℝ →L[ℝ] HilbertSU2 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight carrier

private theorem scalar_evaluation_smooth (K : Representative) (a : ScalarForm K)
    (ha : SmoothTensor ℝ (rankOne K a))
    (X : VectorField (n := 3) (M := Complement K))
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) (Complement K)))) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => a q (X q)) := by
  have h := SmoothFirstCovariantTensor.tensorEvaluation_contMDiffOn ℝ (rankOne K a) ha
    univ isOpen_univ (fun _ => X) (fun _ => hX.contMDiffOn)
  exact (contMDiff_trivial_section_iff (𝓡 3) ℝ _).mp (contMDiffOn_univ.mp h)

private theorem evaluation_frame_sum (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (q : Complement K) (u : TangentSpace (𝓡 3) q) :
    a q u = ∑ j : Fin 3,
      patchedConeCoframe K (n : ℝ) 1 q j u * a q (patchedConeFrame K (n : ℝ) 1 q j) := by
  have he := congrArg (a q) (patchedConeFrame_expansion K hn 1 q u)
  simpa only [map_sum, map_smul, smul_eq_mul] using he.symm

private def liftScalarForm (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (ha : SmoothTensor ℝ (rankOne K a)) : ConeSmoothOneForm K HilbertSU2 :=
  ⟨fun q => coefficientLift.comp (a q), by
    apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
    have hp : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => z.proj) := contMDiff_proj _
    have hEval : ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => a z.proj z.2) := by
      have he : (fun z : TangentBundle (𝓡 3) (Complement K) => a z.proj z.2) =
          fun z => ∑ j : Fin 3, patchedConeCoframe K (n : ℝ) 1 z.proj j z.2 *
            a z.proj (patchedConeFrame K (n : ℝ) 1 z.proj j) :=
        funext (fun z => evaluation_frame_sum K n hn a z.proj z.2)
      rw [he]
      apply contMDiff_finsetSum
      intro j _
      have hσ := scalar_evaluation_smooth K a ha (fun q => patchedConeFrame K (n : ℝ) 1 q j)
        (patchedConeFrame_contMDiff K hn 1 j)
      exact (patchedConeCoframe_contMDiff K hn 1 j).mul (hσ.comp hp)
    exact coefficientLift.contDiff.comp_contMDiff hEval⟩

private theorem liftScalarForm_apply (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (ha : SmoothTensor ℝ (rankOne K a)) (q : Complement K)
    (u : TangentSpace (𝓡 3) q) :
    liftScalarForm K n hn a ha q u = coefficientLift (a q u) := rfl

private theorem compact_lift_in_coordinates (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (ha : SmoothTensor ℝ (rankOne K a))
    (hs : ∀ i : Fin 3, HasCompactSupport (fun q => a q (patchedConeFrame K (n : ℝ) 1 q i)))
    (i : Fin 3) :
    HasCompactSupport (fun q => liftScalarForm K n hn a ha q
      (complementCoordinateFrame K 1 q (Pi.single i 1))) := by
  let X : VectorField (n := 3) (M := Complement K) :=
    fun q => complementCoordinateFrame K 1 q (Pi.single i 1)
  let f (j : Fin 3) (q : Complement K) := patchedConeCoframe K (n : ℝ) 1 q j (X q) *
    a q (patchedConeFrame K (n : ℝ) 1 q j)
  have hf (j : Fin 3) : HasCompactSupport (f j) := (hs j).mul_left
    (f := fun q => patchedConeCoframe K (n : ℝ) 1 q j (X q))
  have he : (fun q => a q (X q)) = fun q => (f 0 + f 1 + f 2) q := by
    funext q
    rw [evaluation_frame_sum K n hn, Fin.sum_univ_three]
    rfl
  have hc : HasCompactSupport (fun q => a q (X q)) := by
    rw [he]
    exact ((hf 0).add (hf 1)).add (hf 2)
  apply hc.mono
  intro q hq
  simp only [Function.mem_support, liftScalarForm_apply] at hq ⊢
  intro hz
  exact hq (by change coefficientLift (a q (X q)) = 0; rw [hz, map_zero])

private theorem scalar_jet_in_fields (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (ha : SmoothTensor ℝ (rankOne K a))
    (X Y : VectorField (n := 3) (M := Complement K)) (q : Complement K)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 3) (Complement K))) q)
    (hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 3) (Complement K))) q) :
    scalarJet K n hn a q (X q) (Y q) =
      mvfderiv (𝓡 3) (fun p => a p (Y p)) q (X q) -
        a q (leviCivitaFormula (BoundaryConeMetric.metric K (n : ℝ) hn) Y X q) := by
  let g := BoundaryConeMetric.metric K (n : ℝ) hn
  let D := trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ
  let Z : Fin 2 → VectorField (n := 3) (M := Complement K) := ![X,Y]
  have hZ (i : Fin 2) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, Z i p⟩ : TangentBundle (𝓡 3) (Complement K))) q := by
    fin_cases i
    · exact hX
    · exact hY
  have ht := (FirstCovariantTensor.covariantStep_eq_firstTensor ℝ g D (rankOne K a) ha q Z hZ).trans
    (congrFun (FirstCovariantTensor.firstTensor_full_value ℝ g D (rankOne K a) ha q)
      (fun j => Z j q))
  have hvalues : (fun j => Z j q) = ![X q,Y q] := by
    funext j
    fin_cases j <;> rfl
  rw [hvalues] at ht
  change _ = scalarJet K n hn a q (X q) (Y q) at ht
  rw [← ht]
  dsimp only [covariantStep]
  rw [Fin.sum_univ_one]
  rfl

private def zeroMatrixForm (K : Representative) :
    TangentMatrixForm (𝓡 3) (M := Complement K) := 0

private theorem zeroMatrixForm_su2 (K : Representative) :
    ∀ p u, zeroMatrixForm K p u ∈ su2 := by
  intro p u
  exact su2.toSubmodule.zero_mem

private theorem zeroMatrixForm_smooth (K : Representative) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => zeroMatrixForm K z.proj z.2) :=
  contMDiff_const

private abbrev zeroHilbertConnection (K : Representative) :=
  hilbertNativeAdjointConnection (𝓡 3) (zeroMatrixForm K) (zeroMatrixForm_su2 K)

private theorem zero_connection_lift (K : Representative) (f : Complement K → ℝ)
    (q : Complement K) (u : TangentSpace (𝓡 3) q)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f q) :
    zeroHilbertConnection K (fun p => coefficientLift (f p)) q u =
      coefficientLift (mvfderiv (𝓡 3) f q u) := by
  have hz : tangentFormToSU2 (𝓡 3) (zeroMatrixForm K) (zeroMatrixForm_su2 K) q u = 0 := by
    apply Subtype.ext
    rfl
  change hilbertNativeAdjointConnection (𝓡 3) (zeroMatrixForm K) (zeroMatrixForm_su2 K)
    (fun p => coefficientLift (f p)) q u = _
  rw [hilbertNativeAdjointConnection_apply, hz, clm_mvfderiv_comp (𝓡 3) coefficientLift hf]
  simp only [ContinuousLinearMap.comp_apply, adjoint_apply, zero_lie, map_zero, add_zero]

private theorem exterior_lift_frame (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (ha : SmoothTensor ℝ (rankOne K a))
    (q : Complement K) (i j : Fin 3) :
    let e := patchedConeFrame K (n : ℝ) 1
    nativeSmoothD1 (zeroHilbertConnection K) (liftScalarForm K n hn a ha) q (e q i) (e q j) =
      coefficientLift (scalarJet K n hn a q (e q i) (e q j) -
        scalarJet K n hn a q (e q j) (e q i)) := by
  intro e
  let X : VectorField (n := 3) (M := Complement K) := fun p => e p i
  let Y : VectorField (n := 3) (M := Complement K) := fun p => e p j
  have hX := patchedConeFrame_contMDiff K hn 1 i
  have hY := patchedConeFrame_contMDiff K hn 1 j
  have hXq := hX.contMDiffAt (x := q)
  have hYq := hY.contMDiffAt (x := q)
  have hXd := hXq.mdifferentiableAt (by simp)
  have hYd := hYq.mdifferentiableAt (by simp)
  have hσX := (scalar_evaluation_smooth K a ha X hX).mdifferentiableAt (by simp) (x := q)
  have hσY := (scalar_evaluation_smooth K a ha Y hY).mdifferentiableAt (by simp) (x := q)
  have ht := LeviCivitaKoszul.torsion_free (BoundaryConeMetric.metric K (n : ℝ) hn) q X Y hXd hYd
  have hx := scalar_jet_in_fields K n hn a ha X Y q hXq hYq
  have hy := scalar_jet_in_fields K n hn a ha Y X q hYq hXq
  rw [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply _ _ _ hXd hYd]
  simp only [liftScalarForm_apply]
  rw [zero_connection_lift K _ q (X q) hσY, zero_connection_lift K _ q (Y q) hσX,
    ← map_sub, ← map_sub, hx, hy, ← ht, map_sub (a q)]
  congr 1
  ring

private abbrev zeroHilbertRegular (K : Representative) :=
  hilbertNativeAdjointConnection_contMDiff (𝓡 3)
    (zeroMatrixForm K) (zeroMatrixForm_su2 K) (zeroMatrixForm_smooth K)

private theorem read_green_pairing (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a b : ScalarForm K) (ha : SmoothTensor ℝ (rankOne K a)) (hb : SmoothTensor ℝ (rankOne K b))
    (q : Complement K) :
    let e := patchedConeFrame K (n : ℝ) 1
    let J (i j : Fin 3) := scalarJet K n hn b q (e q i) (e q j)
    nativeConeOneFormInner K (n : ℝ) 1 q (liftScalarForm K n hn a ha q)
      (nativeSmoothHodgeD1 K hn 1 (zeroHilbertConnection K) (zeroHilbertRegular K)
        (liftScalarForm K n hn b hb) q) =
      ⟪carrier, carrier⟫_ℝ *
      ⟪(WithLp.toLp 2 (fun i => a q (e q i)) : EuclideanSpace ℝ (Fin 3)),
        (WithLp.toLp 2 (![J 1 2-J 2 1,J 2 0-J 0 2,J 0 1-J 1 0] : Fin 3 → ℝ) :
          EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  intro e J
  calc
    _ = ∑ i : Fin 3, ⟪coefficientLift (a q (e q i)),
        coefficientLift (J (coneHodgeFirst i) (coneHodgeSecond i) -
          J (coneHodgeSecond i) (coneHodgeFirst i))⟫_ℝ := by
      unfold nativeConeOneFormInner
      apply Finset.sum_congr rfl
      intro i _
      rw [liftScalarForm_apply, SphereIntegration.nativeSmoothHodgeD1_apply, patchedConeHodgeTwo_frame K hn]
      exact congrArg (fun v : HilbertSU2 => ⟪coefficientLift (a q (e q i)), v⟫_ℝ)
        (exterior_lift_frame K n hn b hb q (coneHodgeFirst i) (coneHodgeSecond i))
    _ = _ := by
      rw [PiLp.inner_apply]
      have hreal (x y : ℝ) : ⟪x, y⟫_ℝ = y * x := rfl
      simp only [coefficientLift, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_smul_right, Fin.sum_univ_three, coneHodgeFirst, coneHodgeSecond,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hreal]
      let c : ℝ := ⟪carrier, carrier⟫_ℝ
      change (J 1 2 - J 2 1) * (a q (e q 0) * c) +
          (J 2 0 - J 0 2) * (a q (e q 1) * c) +
          (J 0 1 - J 1 0) * (a q (e q 2) * c) =
        c * ((J 1 2 - J 2 1) * a q (e q 0) + (J 2 0 - J 0 2) * a q (e q 1) +
          (J 0 1 - J 1 0) * a q (e q 2))
      ring

/-- The compact asymmetric support hypothesis suffices for both integrals and exact Green symmetry. -/
theorem the_original_end_scalar_curl_has_its_actual_symmetric_green_pairing : ExpectedWholeB2366 := by
  intro K n hn hnR P E μ g e D F T read0 J rot a b ha hb hs
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  let α := liftScalarForm K n hnR a ha
  let β := liftScalarForm K n hnR b hb
  have hGreen := nativeConeCurlGreen_integral K hpos 1
    (zeroMatrixForm K) (zeroMatrixForm_su2 K) (zeroMatrixForm_smooth K) α β
    (compact_lift_in_coordinates K n hnR a ha hs)
  let c : ℝ := ⟪carrier, carrier⟫_ℝ
  have hc : c ≠ 0 := fun hz => carrier_ne_zero ((inner_self_eq_zero (𝕜 := ℝ)).mp hz)
  let f : P → ℝ := fun q => ⟪read0 a q, rot b q⟫_ℝ
  let h : P → ℝ := fun q => ⟪read0 b q, rot a q⟫_ℝ
  have hRead₁ := fun q => read_green_pairing K n hnR a b ha hb q
  have hRead₂ := fun q => read_green_pairing K n hnR b a hb ha q
  have hIntegral₁ : Integrable (fun q => c * f q) μ := by
    convert hGreen.1 using 1
    funext q
    exact (hRead₁ q).symm
  have hIntegral₂ : Integrable (fun q => c * h q) μ := by
    convert hGreen.2.1 using 1
    funext q
    exact (hRead₂ q).symm
  refine ⟨(integrable_const_mul_iff hc.isUnit f).mp hIntegral₁,
    (integrable_const_mul_iff hc.isUnit h).mp hIntegral₂, ?_⟩
  apply mul_left_cancel₀ hc
  rw [← integral_const_mul, ← integral_const_mul]
  calc
    (∫ q, c * f q ∂μ) = ∫ q, nativeConeOneFormInner K (n : ℝ) 1 q (α q)
        (nativeSmoothHodgeD1 K hnR 1 (zeroHilbertConnection K) (zeroHilbertRegular K) β q) ∂μ :=
      integral_congr_ae (Eventually.of_forall (fun q => (hRead₁ q).symm))
    _ = ∫ q, nativeConeOneFormInner K (n : ℝ) 1 q (β q)
        (nativeSmoothHodgeD1 K hnR 1 (zeroHilbertConnection K) (zeroHilbertRegular K) α q) ∂μ :=
      hGreen.2.2
    _ = ∫ q, c * h q ∂μ := integral_congr_ae (Eventually.of_forall hRead₂)

end KnotHolonomy.ProofExecution20261113.OriginalEndScalarCurlHasItsActualSymmetricGreenPairing
