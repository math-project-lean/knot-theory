import KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualSpatialRows

noncomputable section

open Set Filter Function Topology Manifold Matrix Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators Matrix ENNReal Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CovariantSobolev

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows

def ExpectedWholeB2375 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let W := WithLp 2 (E × ℝ)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let F := (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : E)
    let readJet := fun (a : F) (q : P) => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let rows := fun J : V => (WithLp.toLp 2
      ((WithLp.toLp 2 (![J (1,2) - J (2,1), J (2,0) - J (0,2), J (0,1) - J (1,0)] :
        Fin 3 → ℝ) : E), -(∑ i : Fin 3, J (i,i))) : W)
    let readGraph := fun (a : F) (q : P) => rows (readJet a q)
    ∀ (a : F) (χ : P → ℝ), SmoothTensor ℝ (T a) → ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ χ →
      let b : F := fun q => χ q • a q
      let dχ := fun q : P => (WithLp.toLp 2 (fun i =>
        mfderiv (𝓡 3) 𝓘(ℝ,ℝ) χ q (e q i)) : E)
      let correction := fun q : P => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        dχ q ij.1 * readZero a q ij.2) : V)
      SmoothTensor ℝ (T b) ∧
      (∀ q, readZero b q = χ q • readZero a q) ∧
      (∀ q (i j : Fin 3), readJet b q (i,j) = χ q * readJet a q (i,j) +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q) (mfderiv (𝓡 3) 𝓘(ℝ,ℝ) χ q (e q i))) * a q (e q j)) ∧
      (∀ q, readGraph b q = χ q • readGraph a q + rows (correction q)) ∧
      (∀ q, (∀ᶠ y in 𝓝 q, χ y = 0) →
        b q = 0 ∧ readZero b q = 0 ∧ readJet b q = 0 ∧ readGraph b q = 0) ∧
      (HasCompactSupport χ →
        IsCompact (closure {q : P | b q ≠ 0}) ∧ HasCompactSupport (readZero b) ∧
          HasCompactSupport (readJet b) ∧ HasCompactSupport (readGraph b)) ∧
      ∀ (A D : ℝ), 0 ≤ A → 0 ≤ D →
        (∀ q, |χ q| ≤ A) → (∀ q, ‖dχ q‖ ≤ D) →
        ∀ (hα : MemLp (readZero a) 2 μ) (hJ : MemLp (readJet a) 2 μ),
          ∃ (hα' : MemLp (readZero b) 2 μ) (hJ' : MemLp (readJet b) 2 μ)
            (hQ : MemLp (readGraph a) 2 μ) (hQ' : MemLp (readGraph b) 2 μ),
            ‖hα'.toLp (readZero b)‖ ≤ A * ‖hα.toLp (readZero a)‖ ∧
            ‖hJ'.toLp (readJet b)‖ ≤
              A * ‖hJ.toLp (readJet a)‖ + 6 * D * ‖hα.toLp (readZero a)‖ ∧
            ‖hQ'.toLp (readGraph b)‖ ≤
              A * ‖hQ.toLp (readGraph a)‖ + 6 * D * ‖hα.toLp (readZero a)‖

open FirstCovariantTensor (covariantStep_eq_firstTensor firstTensor_full_value
  tensorEvaluation_mdifferentiableAt)
open TrivialTensorChartSmoothness (original_smooth_iff_chart)
open private spatialCurl spatialDiv spatialCurl_apply spatialDiv_apply spatial_row_norm_sq_le from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualSpatialRows

private abbrev P3 (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev J3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev W3 := WithLp 2 (E3 × ℝ)
private abbrev I3 := 𝓡 3
private abbrev ScalarForm (K : Representative) := (q : P3 K) → TangentSpace I3 q →L[ℝ] ℝ
private abbrev formTensor {K : Representative} (a : ScalarForm K) (q : P3 K) :=
  ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace I3 q) ℝ (0 : Fin 1) (a q)

private theorem form_cutoff_smooth {K : Representative} (a : ScalarForm K)
    (χ : P3 K → ℝ) (ha : SmoothTensor ℝ (formTensor a))
    (hχ : ContMDiff I3 𝓘(ℝ,ℝ) ∞ χ) :
    SmoothTensor ℝ (formTensor (fun q => χ q • a q)) := by
  apply (original_smooth_iff_chart ℝ _).2
  intro q β
  let c := extChartAt I3 q
  have hScalar : ContDiffOn ℝ ∞ (fun z => χ (c.symm z)) c.target :=
    ((hχ.contMDiffOn (s := (univ : Set (P3 K)))).comp (contMDiffOn_extChartAt_symm (I := I3) (n := ∞) q)
      (fun _ _ => Set.mem_univ _)).contDiffOn
  have hForm := (original_smooth_iff_chart ℝ _).1 ha q β
  change ContDiffOn ℝ ∞ (fun z => χ (c.symm z) * a (c.symm z) (chartFrame q z (β 0))) c.target
  exact hScalar.mul hForm

private theorem form_jet_cutoff {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ScalarForm K) (χ : P3 K → ℝ)
    (ha : SmoothTensor ℝ (formTensor a)) (hχ : ContMDiff I3 𝓘(ℝ,ℝ) ∞ χ)
    (q : P3 K) (i j : Fin 3) :
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let Dref := trivialNativeCovariantDerivative (M := P3 K) I3 ℝ
    let e := patchedConeFrame K (n : ℝ) 1
    jetAt ℝ g Dref (formTensor (fun p => χ p • a p)) 1 q ![e q i,e q j] =
      χ q * jetAt ℝ g Dref (formTensor a) 1 q ![e q i,e q j] +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q) (mfderiv I3 𝓘(ℝ,ℝ) χ q (e q i))) * a q (e q j) := by
  intro g Dref e
  let X (p : P3 K) := e p i
  let Y (p : P3 K) := e p j
  let fields : Fin 2 → CovariantSobolev.VectorField (n := 3) (M := P3 K) := ![X,Y]
  let σ (p : P3 K) := a p (Y p)
  let b : ScalarForm K := fun p => χ p • a p
  have hY : ContMDiffAt I3 (I3.prod 𝓘(ℝ,E3)) ∞
      (fun p => (⟨p,Y p⟩ : TangentBundle I3 (P3 K))) q :=
    (patchedConeFrame_contMDiff K hn 1 j).contMDiffAt
  have hFields (k : Fin 2) : ContMDiffAt I3 (I3.prod 𝓘(ℝ,E3)) ∞
      (fun p => (⟨p,fields k p⟩ : TangentBundle I3 (P3 K))) q := by
    fin_cases k
    · exact (patchedConeFrame_contMDiff K hn 1 i).contMDiffAt
    · exact hY
  have hDirections : (fun k => fields k q) = ![e q i,e q j] := by
    funext k
    fin_cases k <;> rfl
  have hStep (c : ScalarForm K) (hc : SmoothTensor ℝ (formTensor c)) :
      jetAt ℝ g Dref (formTensor c) 1 q ![e q i,e q j] =
        mvfderiv I3 (fun p => c p (Y p)) q (X q) -
          c q (leviCivitaFormula g Y X q) := by
    rw [← hDirections]
    rw [← congrFun (firstTensor_full_value ℝ g Dref (formTensor c) hc q) (fun k => fields k q),
      ← covariantStep_eq_firstTensor ℝ g Dref (formTensor c) hc q fields hFields]
    dsimp only [covariantStep]
    rw [Fin.sum_univ_one]
    rfl
  have hσ : MDifferentiableAt I3 𝓘(ℝ,ℝ) σ q := by
    apply (mdifferentiableAt_trivial_section_iff I3 ℝ σ q).mp
    exact tensorEvaluation_mdifferentiableAt ℝ (formTensor a) ha q
      (fun _ : Fin 1 => Y) (fun _ => hY.mdifferentiableAt (by simp))
  have hDerivative := DFunLike.congr_fun
    (mvfderiv_fun_mul (hχ.contMDiffAt.mdifferentiableAt (by simp)) hσ) (X q)
  rw [hStep b (form_cutoff_smooth a χ ha hχ), hStep a ha]
  change mvfderiv I3 (fun p => χ p * σ p) q (X q) -
      χ q * a q (leviCivitaFormula g Y X q) =
    χ q * (mvfderiv I3 σ q (X q) - a q (leviCivitaFormula g Y X q)) +
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q) (mfderiv I3 𝓘(ℝ,ℝ) χ q (X q))) * σ q
  rw [hDerivative]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  change χ q * mvfderiv I3 σ q (X q) + σ q * (NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q) (mfderiv I3 𝓘(ℝ,ℝ) χ q (X q))) -
      χ q * a q (leviCivitaFormula g Y X q) = _
  ring

private def rows (J : J3) : W3 :=
  (WithLp.toLp 2
    ((WithLp.toLp 2 (![J (1,2) - J (2,1), J (2,0) - J (0,2), J (0,1) - J (1,0)] :
      Fin 3 → ℝ) : E3), -(∑ i : Fin 3, J (i,i))) : W3)

private def rowsCLM : J3 →L[ℝ] W3 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.toContinuousLinearMap.comp
    (spatialCurl.prod spatialDiv)

private theorem rowsCLM_eq (J : J3) : rowsCLM J = rows J := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply WithLp.ofLp_injective 2
    funext i
    exact spatialCurl_apply J i
  · exact spatialDiv_apply J

private theorem rows_norm_le (J : J3) : ‖rowsCLM J‖ ≤ 2 * ‖J‖ := by
  have h := spatial_row_norm_sq_le J
  have h' : ‖rowsCLM J‖ ^ 2 ≤ (2 * ‖J‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖spatialCurl J‖ ^ 2 + ‖spatialDiv J‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith only [h]
  exact le_of_sq_le_sq h' (by positivity)

private def outer (u v : E3) : J3 :=
  WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => u ij.1 * v ij.2)

private theorem outer_norm_le (u v : E3) : ‖outer u v‖ ≤ ‖u‖ * ‖v‖ := by
  have h : ‖outer u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow]
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (u i * v j) ^ 2 = u i ^ 2 * v j ^ 2
    ring
  exact le_of_sq_le_sq h.le (by positivity)

private theorem continuous_outer : Continuous (fun v : E3 × E3 => outer v.1 v.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 3 => ℝ)).comp
  apply continuous_pi
  intro ij
  exact (((EuclideanSpace.proj (𝕜 := ℝ) ij.1).continuous).comp continuous_fst).mul
    (((EuclideanSpace.proj (𝕜 := ℝ) ij.2).continuous).comp continuous_snd)

private theorem differential_read_continuous {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (χ : P3 K → ℝ) (hχ : ContMDiff I3 𝓘(ℝ,ℝ) ∞ χ) :
    Continuous (fun q => (WithLp.toLp 2 (fun i =>
      mfderiv I3 𝓘(ℝ,ℝ) χ q (patchedConeFrame K (n : ℝ) 1 q i)) : E3)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  let F (q : P3 K) : TangentBundle I3 (P3 K) := ⟨q, patchedConeFrame K (n : ℝ) 1 q i⟩
  have hFrame : Continuous F := (patchedConeFrame_contMDiff K hn 1 i).continuous
  have hMap : Continuous (tangentMap I3 𝓘(ℝ,ℝ) χ) := hχ.continuous_tangentMap (by simp)
  have hCoord := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous
  exact continuous_snd.comp (hCoord.comp (hMap.comp hFrame))

private theorem lp_bound {P E F G : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ : Measure P} {a : P → E} {b : P → F} {c : P → G} (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hc : AEStronglyMeasurable c μ) (h : ∀ q, ‖c q‖ ≤ A * ‖a q‖ + B * ‖b q‖) :
    ∃ hc' : MemLp c 2 μ, ‖hc'.toLp c‖ ≤ A * ‖ha.toLp a‖ + B * ‖hb.toLp b‖ := by
  let aNorm : P → ℝ := fun q => ‖a q‖
  let bNorm : P → ℝ := fun q => ‖b q‖
  let d : P → ℝ := A • aNorm + B • bNorm
  have hANorm : MemLp aNorm 2 μ := ha.norm
  have hBNorm : MemLp bNorm 2 μ := hb.norm
  have hd : MemLp d 2 μ := (hANorm.const_smul A).add (hBNorm.const_smul B)
  have hc' : MemLp c 2 μ := hd.mono' hc (Eventually.of_forall h)
  have hCmp : ‖hc'.toLp c‖ ≤ ‖hd.toLp d‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hc'.coeFn_toLp, hd.coeFn_toLp] with q hcq hdq
    rw [hcq, hdq]
    exact (h q).trans (le_abs_self _)
  have haEq : ‖hANorm.toLp aNorm‖ = ‖ha.toLp a‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact congrArg ENNReal.toReal (eLpNorm_norm a ha.aestronglyMeasurable)
  have hbEq : ‖hBNorm.toLp bNorm‖ = ‖hb.toLp b‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact congrArg ENNReal.toReal (eLpNorm_norm b hb.aestronglyMeasurable)
  refine ⟨hc', hCmp.trans ?_⟩
  change ‖((hANorm.const_smul A).add (hBNorm.const_smul B)).toLp
    (A • aNorm + B • bNorm)‖ ≤ _
  rw [MemLp.toLp_add (hANorm.const_smul A) (hBNorm.const_smul B),
    MemLp.toLp_const_smul A hANorm, MemLp.toLp_const_smul B hBNorm]
  calc
    _ ≤ ‖A • hANorm.toLp aNorm‖ + ‖B • hBNorm.toLp bNorm‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg hA, Real.norm_of_nonneg hB,
                    haEq, hbEq]

/-- Multiplication by the actual smooth scalar cutoff preserves the spatial graph
on the same original complement, with its physical frame and measure. -/
theorem the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows :
    ExpectedWholeB2375 := by
  intro K n hn hnr P E V W μ g e Dref F T readZero readJet readRows readGraph
    a χ ha hχ b dχ correction
  have hb : SmoothTensor ℝ (T b) := form_cutoff_smooth a χ ha hχ
  have hZero (q : P) : readZero b q = χ q • readZero a q := by
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  have hJet (q : P) (i j : Fin 3) : readJet b q (i,j) = χ q * readJet a q (i,j) +
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q) (mfderiv (𝓡 3) 𝓘(ℝ,ℝ) χ q (e q i))) * a q (e q j) :=
    form_jet_cutoff n hnr a χ ha hχ q i j
  have hJetVector (q : P) : readJet b q = χ q • readJet a q + correction q := by
    apply WithLp.ofLp_injective 2
    funext ij
    exact hJet q ij.1 ij.2
  have hGraphConv (c : F) (q : P) : readGraph c q = rowsCLM (readJet c q) :=
    (rowsCLM_eq _).symm
  have hRowsConv (J : V) : readRows J = rowsCLM J :=
    (rowsCLM_eq J).symm
  have hGraph (q : P) : readGraph b q = χ q • readGraph a q + readRows (correction q) := by
    rw [hGraphConv, hJetVector, hGraphConv, hRowsConv, map_add, map_smul]
  have hLocal (q : P) (hq : ∀ᶠ y in 𝓝 q, χ y = 0) :
      b q = 0 ∧ readZero b q = 0 ∧ readJet b q = 0 ∧ readGraph b q = 0 := by
    have hχzero : χ q = 0 := hq.self_of_nhds
    have hDiff : mfderiv I3 𝓘(ℝ,ℝ) χ q = 0 := by
      have hEq : χ =ᶠ[𝓝 q] (fun _ : P => (0 : ℝ)) := hq
      rw [hEq.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
    have hbq : b q = 0 := by
      change χ q • a q = 0
      rw [hχzero, zero_smul]
    have hαq : readZero b q = 0 := by rw [hZero, hχzero, zero_smul]
    have hJq : readJet b q = 0 := by
      apply WithLp.ofLp_injective 2
      funext ij
      change readJet b q ij = 0
      rw [hJet, hχzero, hDiff]
      simp only [_root_.zero_apply, map_zero, zero_mul, zero_add]
    have hQq : readGraph b q = 0 := by rw [hGraphConv, hJq, map_zero]
    exact ⟨hbq, hαq, hJq, hQq⟩
  refine ⟨hb, hZero, hJet, hGraph, hLocal, ?_, ?_⟩
  · intro hSupport
    have hVan (q : P) (hq : q ∉ tsupport χ) := hLocal q
      (notMem_tsupport_iff_eventuallyEq.mp hq)
    refine ⟨hSupport.of_isClosed_subset isClosed_closure ?_,
      HasCompactSupport.intro hSupport (fun q hq => (hVan q hq).2.1),
      HasCompactSupport.intro hSupport (fun q hq => (hVan q hq).2.2.1),
      HasCompactSupport.intro hSupport (fun q hq => (hVan q hq).2.2.2)⟩
    apply closure_minimal _ isClosed_closure
    intro q hq
    by_contra hq'
    exact hq (hVan q hq').1
  · intro A D hA hD hAbound hDbound hα hJ
    have hχM : AEStronglyMeasurable χ μ := hχ.continuous.aestronglyMeasurable
    have hdχM : AEStronglyMeasurable dχ μ :=
      (differential_read_continuous n hnr χ hχ).aestronglyMeasurable
    have hCorrM : AEStronglyMeasurable correction μ :=
      continuous_outer.comp_aestronglyMeasurable (hdχM.prodMk hα.aestronglyMeasurable)
    have hαbM : AEStronglyMeasurable (readZero b) μ := by
      convert hχM.smul hα.aestronglyMeasurable using 1
      exact funext hZero
    have hJbM : AEStronglyMeasurable (readJet b) μ := by
      convert (hχM.smul hJ.aestronglyMeasurable).add hCorrM using 1
      exact funext hJetVector
    have hQ : MemLp (readGraph a) 2 μ := by
      rw [show readGraph a = rowsCLM ∘ readJet a from funext (hGraphConv a)]
      exact rowsCLM.comp_memLp' hJ
    have hQbM : AEStronglyMeasurable (readGraph b) μ := by
      rw [show readGraph b = rowsCLM ∘ readJet b from funext (hGraphConv b)]
      exact rowsCLM.continuous.comp_aestronglyMeasurable hJbM
    obtain ⟨hα', hαNorm⟩ := lp_bound A 0 hA le_rfl hα hα hαbM (by
      intro q
      rw [hZero, norm_smul, Real.norm_eq_abs, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (hAbound q) (norm_nonneg _))
    have hCorr (q : P) : ‖correction q‖ ≤ D * ‖readZero a q‖ :=
      (outer_norm_le _ _).trans (mul_le_mul_of_nonneg_right (hDbound q) (norm_nonneg _))
    have hCorrJ (q : P) : ‖correction q‖ ≤ 6 * D * ‖readZero a q‖ :=
      (hCorr q).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hCorrQ (q : P) : ‖readRows (correction q)‖ ≤ 6 * D * ‖readZero a q‖ := by
      rw [hRowsConv]
      refine (rows_norm_le _).trans ((mul_le_mul_of_nonneg_left (hCorr q) (by norm_num)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    obtain ⟨hJ', hJNorm⟩ := lp_bound A (6 * D) hA (by positivity) hJ hα hJbM (by
      intro q
      rw [hJetVector]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hCorrJ q))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hAbound q) (norm_nonneg _))
    obtain ⟨hQ', hQNorm⟩ := lp_bound A (6 * D) hA (by positivity) hQ hα hQbM (by
      intro q
      rw [hGraph]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hCorrQ q))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hAbound q) (norm_nonneg _))
    exact ⟨hα', hJ', hQ, hQ', by simpa only [zero_mul, add_zero] using hαNorm, hJNorm, hQNorm⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows
