import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualSpatialRows
import KnotHolonomy.ProofExecution20261113.OriginalEndVanishingCurlSuppliesItsActualRegularAndAxisClosedness
import KnotHolonomy.ProofExecution20261113.OriginalEndCompactWeakTestsReachTheirActualGlobalPrimitive

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndScalarGraphSmoothCoreKernelIsActuallyZero

set_option linter.unusedVariables false in
def ExpectedWholeB2356 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let H := Lp L 2 μ
    let H₁ := Lp V 2 μ
    let W := H × Lp ℝ 2 μ
    let E := ℝ × E2
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    let liftOnAxis := fun (a : F) =>
      ∀ s : Circle,
        ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
          let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
          ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
            (∀ c x, x ∈ U → ∀ v : E, α (R c x) (R c v) = α x v) ∧
            ∀ x ∈ U, x.2 ≠ 0 →
              ∃ hx : Φ s x ∉ range K, ∀ v : E,
                let q : P := ⟨Φ s x,hx⟩
                α x v = a q
                  ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                    (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let Core := {a : F // CovariantSobolev.SmoothTensor ℝ (T a) ∧ liftOnAxis a ∧
      MemLp (readZero a) 2 μ ∧ MemLp (readJet a) 2 μ}
    let graph := fun a : Core => (WithLp.toLp 2
      (a.property.2.2.1.toLp (readZero a.val), a.property.2.2.2.toLp (readJet a.val)) :
        WithLp 2 (H × H₁))
    let X := (Submodule.span ℝ (range graph)).topologicalClosure
    let A := fun (x : X) => (WithLp.ofLp x.val).2
    let curl := fun (v : V) => (![
      v (1,2) - v (2,1), v (2,0) - v (0,2), v (0,1) - v (1,0)] : Fin 3 → ℝ)
    let div := fun (v : V) => -(∑ i : Fin 3, v (i,i))
    let grad := fun (f : P → ℝ) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q (e q i)) : L)
    let inGraph := fun a : Core => (⟨graph a,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,rfl⟩)⟩ : X)
    ∃ Q : X →L[ℝ] WithLp 2 W,
      (∀ x : X, ∀ᵐ q ∂μ,
        (∀ i : Fin 3, (WithLp.ofLp (Q x)).1 q i = curl (A x q) i) ∧
          (WithLp.ofLp (Q x)).2 q = div (A x q)) ∧
      (∀ x : X, ‖Q x‖ ^ 2 ≤ 4 * ‖A x‖ ^ 2) ∧
      (∀ x : X, ‖Q x‖ ^ 2 = ∫ q, ‖(WithLp.ofLp (Q x)).1 q‖ ^ 2 +
        ((WithLp.ofLp (Q x)).2 q) ^ 2 ∂μ) ∧
      (∀ x : X, Q x = 0 ↔ ∀ᵐ q ∂μ, (∀ i : Fin 3, curl (A x q) i = 0) ∧ div (A x q) = 0) ∧
      ∀ (p₀ : S3) (a : Core), Q (inGraph a) = 0 →
        (∀ f : P → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
          MemLp (grad f) 2 μ → (∫ q, ⟪readZero a.val q, grad f q⟫_ℝ ∂μ) = 0) →
        (∀ q : P, a.val q = 0) ∧ inGraph a = 0

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private def ambientForm (K : Representative)
    (a : ∀ q : Complement K, TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (p : S3) : TangentSpace (𝓡 3) p →L[ℝ] ℝ := by
  classical
  exact if hp : p ∉ range K then
    let q : Complement K := ⟨p, hp⟩
    (a q).comp (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q).inverse
  else 0

private theorem ambientForm_at (K : Representative)
    (a : ∀ q : Complement K, TangentSpace (𝓡 3) q →L[ℝ] ℝ) (q : Complement K) :
    ambientForm K a q.val =
      (a q).comp (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q).inverse := by
  have hq : q.val ∉ range K := q.property
  simp only [ambientForm, dite_eq_left hq]

private theorem ambientForm_restrict (K : Representative)
    (a : ∀ q : Complement K, TangentSpace (𝓡 3) q →L[ℝ] ℝ) (q : Complement K) :
    (ambientForm K a q.val).comp
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q) = a q := by
  rw [ambientForm_at]
  let inclusion : Model 3 →L[ℝ] Model 3 :=
    mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q
  let form : Model 3 →L[ℝ] ℝ := a q
  change (form.comp inclusion.inverse).comp inclusion = form
  have hInclusion : inclusion = ContinuousLinearMap.id ℝ (Model 3) :=
    OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_boundary_inclusion_derivative_is_identity K q
  simp only [hInclusion, ContinuousLinearMap.inverse_id, ContinuousLinearMap.comp_id]

private theorem actual_frame_reading_continuous (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ∀ q : Complement K, TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (i : Fin 3) :
    let T := fun q : Complement K => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    CovariantSobolev.SmoothTensor ℝ T →
      Continuous (fun q => a q (patchedConeFrame K (n : ℝ) 1 q i)) := by
  intro T hT
  let X : Fin 1 → CovariantSobolev.VectorField (n := 3) (M := Complement K) :=
    fun _ q => patchedConeFrame K (n : ℝ) 1 q i
  have hX (j : Fin 1) : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, X j q⟩ : TangentBundle (𝓡 3) (Complement K))) univ :=
    (patchedConeFrame_contMDiff K hn 1 i).contMDiffOn
  have hEval := SmoothFirstCovariantTensor.tensorEvaluation_contMDiffOn
    ℝ T hT univ isOpen_univ X hX
  have hScalar : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun q => T q (fun j => X j q)) := by
    intro q
    exact (contMDiffAt_trivial_section_iff (𝓡 3) ℝ _ q).mp
      ((hEval q (mem_univ q)).contMDiffAt (by simp))
  exact hScalar.continuous

/-- On the literal smooth core the actual spatial graph operator has trivial kernel
under the compact weak tests, using its own curl rows and the same lifted form. -/
theorem the_same_original_end_scalar_graph_smooth_core_kernel_is_actually_zero :
    ExpectedWholeB2356 := by
  classical
  intro K n hn hnr P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core graph X
    A curl div grad inGraph
  obtain ⟨Q, hRows, hBound, hEnergy, hKernel⟩ :=
    OriginalEndScalarOneFormGraphHasItsActualSpatialRows.the_same_original_end_scalar_one_form_graph_has_its_actual_spatial_rows
      K n hn hnr
  refine ⟨Q, hRows, hBound, hEnergy, hKernel, ?_⟩
  intro p₀ a hQ hWeak
  have hCurlGraph := (hKernel (inGraph a)).mp hQ
  have hJetAE : (A (inGraph a) : P → V) =ᵐ[μ] readJet a.val :=
    a.property.2.2.2.coeFn_toLp
  let J := fun (B : CovariantSobolev.Tensor (n := 3) (V := Bundle.Trivial P ℝ) 1)
      (q : P) (i j : Fin 3) =>
    CovariantSobolev.jetAt ℝ g Dref B 1 q ![e q i,e q j]
  have hCurl : ∀ᵐ q ∂μ,
      J (T a.val) q 1 2 = J (T a.val) q 2 1 ∧
      J (T a.val) q 2 0 = J (T a.val) q 0 2 ∧
      J (T a.val) q 0 1 = J (T a.val) q 1 0 := by
    filter_upwards [hCurlGraph, hJetAE] with q hq hJet
    have hqCurl (i : Fin 3) : curl (readJet a.val q) i = 0 := by
      rw [← hJet]
      exact hq.1 i
    exact ⟨sub_eq_zero.mp (hqCurl 0), sub_eq_zero.mp (hqCurl 1), sub_eq_zero.mp (hqCurl 2)⟩
  let ambient : ∀ p : S3, TangentSpace (𝓡 3) p →L[ℝ] ℝ := ambientForm K a.val
  let inclusion := fun q : P => mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q
  have hRestrict (q : P) : (ambient q.val).comp (inclusion q) = a.val q :=
    ambientForm_restrict K a.val q
  let restricted : F := fun q => (ambient q.val).comp (inclusion q)
  have hRestricted : restricted = a.val := funext hRestrict
  have hSmooth : CovariantSobolev.SmoothTensor ℝ (T restricted) := by
    rw [hRestricted]
    exact a.property.1
  have hAmbientCurl : ∀ᵐ q ∂μ,
      J (T restricted) q 1 2 = J (T restricted) q 2 1 ∧
      J (T restricted) q 2 0 = J (T restricted) q 0 2 ∧
      J (T restricted) q 0 1 = J (T restricted) q 1 0 := by
    rw [hRestricted]
    exact hCurl
  choose radius hRadius using a.property.2.1
  choose aTube hTube using (fun s => (hRadius s).2.2)
  let U := fun s : Circle => Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) (radius s)
  have hAmbientTube (s : Circle) :
      0 < radius s ∧ radius s ≤ tubeRadius K ∧
      ContDiffOn ℝ ∞ (aTube s) (U s) ∧
      (∀ c x, x ∈ U s → ∀ v : E, aTube s (R c x) (R c v) = aTube s x v) ∧
      (∀ x ∈ U s, x.2 ≠ 0 → ∀ v : E,
        aTube s x v = ambient (Φ s x) (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))) := by
    refine ⟨(hRadius s).1, (hRadius s).2.1, (hTube s).1, (hTube s).2.1, ?_⟩
    intro x hx hx0 v
    obtain ⟨hReg, hPull⟩ := (hTube s).2.2 x hx hx0
    let q : P := ⟨Φ s x, hReg⟩
    let w := mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
    exact (hPull v).trans (DFunLike.congr_fun (ambientForm_at K a.val q).symm w)
  obtain ⟨hRegularClosed, hAxisClosed⟩ :=
    OriginalEndVanishingCurlSuppliesItsActualRegularAndAxisClosedness.the_same_original_end_vanishing_curl_supplies_its_actual_regular_and_axis_closedness
      K n ambient radius aTube hn hnr hSmooth hAmbientCurl hAmbientTube
  let ambientRead : P → L := fun q =>
    WithLp.toLp 2 (fun i : Fin 3 => ambient q.val (inclusion q (e q i)))
  have hRead : ambientRead = readZero a.val := by
    change readZero restricted = readZero a.val
    rw [hRestricted]
  have hReadLp : MemLp ambientRead 2 μ := by
    rw [hRead]
    exact a.property.2.2.1
  have hWeakAmbient (f : P → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
      (hCompact : HasCompactSupport f) (hGrad : MemLp (grad f) 2 μ) :
      (∫ q, ⟪ambientRead q, grad f q⟫_ℝ ∂μ) = 0 := by
    rw [hRead]
    exact hWeak f hf hCompact hGrad
  obtain ⟨hAmbientAE, _⟩ :=
    OriginalEndCompactWeakTestsReachTheirActualGlobalPrimitive.the_original_end_compact_weak_tests_reach_their_actual_global_primitive.2
      K n p₀ ambient radius aTube hn hRegularClosed hAxisClosed hReadLp hWeakAmbient
  change ∀ᵐ q ∂μ, ambientRead q = 0 at hAmbientAE
  have hReadAE : ∀ᵐ q ∂μ, readZero a.val q = 0 := by
    rw [← hRead]
    exact hAmbientAE
  let _ : μ.IsOpenPosMeasure := FixedCone.patchedConeMeasure_fullSupport K hnr
  have hAllRows (i : Fin 3) : (fun q => a.val q (e q i)) = (fun _ => 0) :=
    Measure.eq_of_ae_eq
      (hReadAE.mono (fun q hq => congrArg (fun v : L => v i) hq))
      (actual_frame_reading_continuous K n hnr a.val i a.property.1) continuous_const
  have hPointwise (q : P) : a.val q = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change a.val q v = 0
    obtain ⟨c, hc⟩ := patchedConeFrameMap_surjective K hnr 1 q v
    rw [← hc, patchedConeFrameMap_apply, map_sum]
    change (∑ i : Fin 3, a.val q (c i • e q i)) = 0
    have hRow (i : Fin 3) : a.val q (e q i) = 0 := congrFun (hAllRows i) q
    simp only [map_smul, hRow, smul_zero, Finset.sum_const_zero]
  refine ⟨hPointwise, ?_⟩
  have hTensorZero : T a.val = 0 := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    change a.val q (v 0) = 0
    exact DFunLike.congr_fun (hPointwise q) (v 0)
  have hFirstZero (q : P) : readJet a.val q = 0 := by
    apply WithLp.ofLp_injective 2
    funext ij
    change J (T a.val) q ij.1 ij.2 = 0
    simp only [hTensorZero, J, CovariantSobolev.jetAt_zero]
  have hZeroRead (q : P) : readZero a.val q = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    change a.val q (e q i) = 0
    exact congrFun (hAllRows i) q
  have hValueLpZero : a.property.2.2.1.toLp (readZero a.val) = 0 := by
    simpa only [MemLp.toLp_zero] using a.property.2.2.1.toLp_congr
      (MemLp.zero : MemLp (0 : P → L) 2 μ) (Filter.Eventually.of_forall hZeroRead)
  have hJetLpZero : a.property.2.2.2.toLp (readJet a.val) = 0 := by
    simpa only [MemLp.toLp_zero] using a.property.2.2.2.toLp_congr
      (MemLp.zero : MemLp (0 : P → V) 2 μ) (Filter.Eventually.of_forall hFirstZero)
  apply Subtype.ext
  change WithLp.toLp 2 (a.property.2.2.1.toLp (readZero a.val),
    a.property.2.2.2.toLp (readJet a.val)) = 0
  rw [hValueLpZero, hJetLpZero]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalEndScalarGraphSmoothCoreKernelIsActuallyZero
