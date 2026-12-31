import KnotHolonomy.ProofExecution20261113.OriginalDeckFirstLineHasItsSameAdaptedDiskFrames
import KnotHolonomy.ProofExecution20261113.S4OriginalFirstLineIsParallelOnItsPhysicalDisks
import KnotHolonomy.ProofExecution20261113.OriginalFirstLineCurvatureIsTheCurlOfItsDiskConnection
import KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisCurvatureInItsOrientedDisks
import KnotHolonomy.ProofExecution20261113.OriginalNativeUnitaryFrameNormalizesItsOwnDeterminant
import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Module
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option debug.skipKernelTC false

open Bundle
open scoped BigOperators InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisFramesGiveTheLiteralLineConnectionCurl

universe u

open ASDSectors

private abbrev Sphere := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Disk := EuclideanSpace ℝ (Fin 2)
private abbrev Ambient (n : ℕ) := EuclideanSpace ℂ (Fin n)

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B813:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c3de081654d2_B813_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev S4 := S4StereographicMetric.S4
private abbrev FiberModel := ASDSectors.SU2Model
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Frame (E : NativeSU2Bundle.{u} S4) := Fin 2 → (p : S4) → E.Fiber p

private abbrev SmoothSection (E : NativeSU2Bundle.{u} S4)
    (U : Set S4) (s : (p : S4) → E.Fiber p) :=
  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
    (fun p => TotalSpace.mk' FiberModel p (s p)) U

private abbrev SmoothFrame (E : NativeSU2Bundle.{u} S4) (U : Set S4) (s : Frame E) :=
  ∀ i, SmoothSection E U (s i)

private abbrev readFrame {E : NativeSU2Bundle.{u} S4} (t s : Frame E) (p : S4) : Mat :=
  Matrix.of (fun i j => inner ℂ (t i p) (s j p))

private abbrev chartFrame (E : NativeSU2Bundle.{u} S4) (a : S4) : Frame E :=
  fun i p => (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ i)

private abbrev chartRead (E : NativeSU2Bundle.{u} S4) (a : S4) (s : Frame E) (p : S4) : Mat :=
  Matrix.of (fun i j => ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p (s j p)) i)

private theorem smooth_pair (E : NativeSU2Bundle.{u} S4) (U : Set S4) (hU : IsOpen U)
    (s t : (p : S4) → E.Fiber p) (hs : SmoothSection E U s) (ht : SmoothSection E U t) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => inner ℂ (s p) (t p)) U :=
  (OriginalNativeUnitaryFrameNormalizesItsOwnDeterminant.the_same_native_hermitian_pair_and_determinant_are_smooth_on_open
    E U s t hU hs ht).1

private theorem chart_frame_smooth (E : NativeSU2Bundle.{u} S4) (a : S4) (j : Fin 2) :
    SmoothSection E (S4LocalTwistedCharts.fundamentalChart E a).baseSet (chartFrame E a j) := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hp
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q : S4 => TotalSpace.mk' FiberModel q (EuclideanSpace.basisFun (Fin 2) ℂ j)) p := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := EuclideanSpace.basisFun (Fin 2) ℂ j) (x := p))
  apply (hf.clm_bundle_apply hc).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  change TotalSpace.mk' FiberModel q (e.symmL ℂ q _) = TotalSpace.mk' FiberModel q (e.symmL ℝ q _)
  congr 1
  rw [e.symmL_apply hq, e.symmL_apply hq]

private theorem chart_read_smooth_at (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (s : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞ (fun q => TotalSpace.mk' FiberModel q (s q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, FiberModel) ∞
      (fun q => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (s q)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hm : (⟨p, s p⟩ : TotalSpace FiberModel E.Fiber) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hm).contMDiffAt (e.open_source.mem_nhds hm)
  apply ((he.comp p hs).snd).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact e.continuousLinearMapAt_apply_of_mem ℂ hq (s q)

private theorem chart_coords_sum (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (z : E.Fiber p) :
    (∑ i : Fin 2, ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p z) i •
      chartFrame E a i p) = z := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let c := e.continuousLinearMapAt ℂ p z
  have hc : (∑ i : Fin 2, c i • b i) = c := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr c
  calc
    (∑ i : Fin 2, c i • chartFrame E a i p) =
        e.symmL ℂ p (∑ i : Fin 2, c i • b i) := by
      change (∑ i : Fin 2, c i • e.symmL ℂ p (b i)) = _
      simp only [map_sum, map_smul]
    _ = z := by rw [hc]; exact e.symmL_continuousLinearMapAt hp z

private theorem pair_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : Fin 2 → V) (z x : V) (c : Fin 2 → ℂ) (hz : (∑ i, c i • b i) = z) :
    (∑ i, inner ℂ x (b i) * c i) = inner ℂ x z := by
  rw [← hz, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, mul_comm]

private theorem chart_products (E : NativeSU2Bundle.{u} S4) (a p : S4) (s : Frame E)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (hs : Orthonormal ℂ (fun i => s i p))
    (hsum : ∀ z, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) :
    readFrame s (chartFrame E a) p * chartRead E a s p = 1 ∧
    chartRead E a s p * readFrame s (chartFrame E a) p = 1 := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [pair_sum (fun i => chartFrame E a i p) (s j p) (s i p) _
      (chart_coords_sum E a p hp (s j p))]
    exact orthonormal_iff_ite.mp hs i j
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hb := congrArg (fun v => (e.continuousLinearMapAt ℂ p v) i) (hsum (chartFrame E a j p))
    simp only [map_sum, map_smul] at hb
    calc
      _ = (e.continuousLinearMapAt ℂ p (chartFrame E a j p)) i := by
        rw [← hb]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by
        change (e.continuousLinearMapAt ℂ p (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j))) i = _
        rw [e.continuousLinearMapAt_symmL hp]
        simp [EuclideanSpace.basisFun_apply]

private theorem complex_section_smul_at (E : NativeSU2Bundle.{u} S4)
    (f : S4 → ℂ) (s : (q : S4) → E.Fiber q) (p : S4)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f p)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q => TotalSpace.mk' FiberModel q (s q)) p) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q => TotalSpace.mk' FiberModel q (f q • s q)) p := by
  rw [Bundle.contMDiffAt_section] at hs ⊢
  let e := trivializationAt FiberModel E.Fiber p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt FiberModel E.Fiber p
  have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, FiberModel) ∞ (fun q => f q • (e ⟨q, s q⟩).2) p :=
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := FiberModel)).contMDiff.contMDiffAt.comp p
      (hf.prodMk_space hs)
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.linear ℂ hq).2 (f q) (s q)

private theorem second_column_scale (E : NativeSU2Bundle.{u} S4)
    (q : S4) (v w : E.Fiber q) (c : ℂ) :
    E.determinant q ![v, c • w] = c * E.determinant q ![v, w] := by
  let D := (E.determinant q).toAlternatingMap
  have hc : Function.update (![v, w] : Fin 2 → E.Fiber q) 1 (c • w) = ![v, c • w] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hw : Function.update (![v, w] : Fin 2 → E.Fiber q) 1 w = ![v, w] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa [D, hc, hw, smul_eq_mul] using D.map_update_smul ![v, w] 1 c w

private theorem native_orthonormal_reconstruction (E : NativeSU2Bundle.{u} S4)
    (q : S4) (v : Fin 2 → E.Fiber q) (hv : Orthonormal ℂ v) (w : E.Fiber q) :
    (∑ i : Fin 2, inner ℂ (v i) w • v i) = w := by
  let ref := fun i : Fin 2 => S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q i q
  have hmem : q ∈ (S4LocalTwistedCharts.fundamentalChart E q).baseSet :=
    mem_baseSet_trivializationAt SU2Model E.Fiber q
  have href : Orthonormal ℂ ref ∧
      ∀ z : E.Fiber q, (∑ i : Fin 2, inner ℂ (ref i) z • ref i) = z :=
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns_spec E q).2 q hmem
  have hrefSpan : ⊤ ≤ Submodule.span ℂ (range ref) := by
    intro z _
    have hz : (∑ i : Fin 2, inner ℂ (ref i) z • ref i) ∈ Submodule.span ℂ (range ref) :=
      Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rwa [href.2 z] at hz
  let b : Module.Basis (Fin 2) ℂ (E.Fiber q) :=
    Module.Basis.mk href.1.linearIndependent hrefSpan
  let _ : FiniteDimensional ℂ (E.Fiber q) := Module.Finite.of_basis b
  have hdim : Fintype.card (Fin 2) = Module.finrank ℂ (E.Fiber q) :=
    (Module.finrank_eq_card_basis b).symm
  have hvSpan : ⊤ ≤ Submodule.span ℂ (range v) :=
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank hdim).ge
  simpa only [OrthonormalBasis.coe_mk] using (OrthonormalBasis.mk hv hvSpan).sum_repr' w

run_cmd recordBoundary "ORIGINAL_PAIRING_AND_FIBRE_ALGEBRA"

private def physicalChart (c : Bool) : OpenPartialHomeomorph Sphere E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem physicalChart_target (c : Bool) : (physicalChart c).target = Set.univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem physicalChart_inverse (c : Bool) (x : E4) :
    (physicalChart c).symm x = S4StereographicMetric.sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x)
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x)

private theorem physicalChart_left_read (c : Bool) (x : E4) :
    physicalChart c (S4StereographicMetric.sphereMap c x) = x := by
  rw [← physicalChart_inverse c x]
  exact (physicalChart c).right_inv (by rw [physicalChart_target]; exact Set.mem_univ _)

private theorem physicalChart_on_source (c : Bool) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (physicalChart c) (physicalChart c).source := by
  cases c
  · exact RoundS4CyclicGeometry.chartZeroOPH_smooth
  · exact RoundS4CyclicGeometry.chartInfinityOPH_smooth

private theorem sphereMap_mem_physical_source (c : Bool) (x : E4) :
    S4StereographicMetric.sphereMap c x ∈ (physicalChart c).source := by
  rw [← physicalChart_inverse c x]
  exact (physicalChart c).mapsTo_symm (by rw [physicalChart_target]; exact Set.mem_univ _)

private theorem smooth_complex_evaluation (n : ℕ) :
    ContDiff ℝ ∞ (fun p : (Ambient n →L[ℂ] FiberModel) × Ambient n => p.1 p.2) := by
  let B : (Ambient n →L[ℂ] FiberModel) →L[ℝ] Ambient n →L[ℝ] FiberModel :=
    (ContinuousLinearMap.flip (ContinuousLinearMap.apply ℂ FiberModel :
      Ambient n →L[ℂ] (Ambient n →L[ℂ] FiberModel) →L[ℂ] FiberModel)).bilinearRestrictScalars ℝ
  exact B.isBoundedBilinearMap.contDiff

private theorem same_native_readback_smooth (E : ASDSectors.NativeSU2Bundle.{u} Sphere) (n : ℕ)
    (R : (p : Sphere) → Ambient n →L[ℂ] E.Fiber p)
    (hRead : ∀ a : Sphere,
      let t := S4LocalTwistedCharts.fundamentalChart E a;
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient n →L[ℂ] FiberModel) ∞
        (fun p => (t.continuousLinearMapAt ℂ p).comp (R p)) t.baseSet)
    {V : Set Sphere} (hV : IsOpen V) {f : Sphere → Ambient n}
    (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient n) ∞ f V) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun p => Bundle.TotalSpace.mk' FiberModel p (R p (f p))) V := by
  intro p hp
  let t := S4LocalTwistedCharts.fundamentalChart E p
  have hpT : p ∈ t.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt FiberModel E.Fiber p
  have hR := (hRead p p hpT).contMDiffAt (t.open_baseSet.mem_nhds hpT)
  have hfAt := (hf p hp).contMDiffAt (hV.mem_nhds hp)
  have hEval := (smooth_complex_evaluation n).comp_contMDiffAt (hR.prodMk_space hfAt)
  apply ContMDiffAt.contMDiffWithinAt
  apply (t.contMDiffAt_section_iff hpT).mpr
  apply hEval.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hpT] with q hq
  exact (t.continuousLinearMapAt_apply_of_mem ℂ hq (R q (f q))).symm

private def diskEmbedding : Disk →L[ℝ] E4 :=
  (show Disk →ₗ[ℝ] E4 from
    { toFun := fun z => !₂[z 0,z 1,0,0]
      map_add' := by
        intro z w
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp
      map_smul' := by
        intro r z
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp }).toContinuousLinearMap

private theorem matrixDerivative {D : Disk → Mat} {z w : Disk}
    (hD : DifferentiableAt ℝ D z) (u : FiberModel) :
    fderiv ℝ (fun x => Matrix.toEuclideanLin (D x) u) z w =
      Matrix.toEuclideanLin (fderiv ℝ D z w) u := by
  let L : Mat →L[ℝ] FiberModel := (((((LinearMap.applyₗ (R := ℂ) (M := FiberModel) (M₂ := FiberModel) u) :
    (FiberModel →ₗ[ℂ] FiberModel) →ₗ[ℂ] FiberModel).comp
      (Matrix.toEuclideanLin : Mat ≃ₗ[ℂ] FiberModel →ₗ[ℂ] FiberModel).toLinearMap).restrictScalars ℝ)).toContinuousLinearMap
  exact congrArg (fun T : Disk →L[ℝ] FiberModel => T w) (L.hasFDerivAt.comp z hD.hasFDerivAt).fderiv

private def diskReadLinear : E4 →L[ℝ] Disk :=
  (show E4 →ₗ[ℝ] Disk from
    { toFun := fun x => !₂[x 0,x 1]
      map_add' := by
        intro x y
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp
      map_smul' := by
        intro r x
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp }).toContinuousLinearMap

private theorem diskRead_embedding (x : Disk) : diskReadLinear (diskEmbedding x) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

private theorem normalized_pointwise (E : NativeSU2Bundle.{u} S4) (p : S4)
    (v w : E.Fiber p) (h : Orthonormal ℂ (![v,w] : Fin 2 → E.Fiber p)) :
    let z := E.determinant p ![v,w];
    let s : Fin 2 → E.Fiber p := ![v,z⁻¹ • w];
    ‖z‖ = 1 ∧ Orthonormal ℂ s ∧ E.determinant p s = 1 ∧
      ∀ a : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i) a • s i) = a := by
  intro z s
  have hv : ‖v‖ = 1 := h.norm_eq_one (0 : Fin 2)
  have hw : ‖w‖ = 1 := h.norm_eq_one (1 : Fin 2)
  have hvw : inner ℂ v w = 0 := by
    simpa using orthonormal_iff_ite.mp h (0 : Fin 2) 1
  have hwv : inner ℂ w v = 0 := inner_eq_zero_symm.mp hvw
  have hNorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      simpa [z,hv,hw,hvw,hwv] using E.determinant_normalized p v w
    nlinarith [norm_nonneg z]
  have hNe : z ≠ 0 := by intro hz; simp [hz] at hNorm
  have hWn : ‖z⁻¹ • w‖ = 1 := by rw [norm_smul,norm_inv,hNorm,hw,inv_one,mul_one]
  have hvw' : inner ℂ v (z⁻¹ • w) = 0 := by simp [inner_smul_right,hvw]
  have hwv' : inner ℂ (z⁻¹ • w) v = 0 := by simp [inner_smul_left,hwv]
  have hON : Orthonormal ℂ s := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s,inner_self_eq_norm_sq_to_K,hv,hWn,hvw',hwv']
  have hDet : E.determinant p s = 1 := calc
    _ = z⁻¹ * z := second_column_scale E p v w z⁻¹
    _ = _ := inv_mul_cancel₀ hNe
  exact ⟨hNorm,hON,hDet,native_orthonormal_reconstruction E p s hON⟩

private theorem disk_columns_smooth {q : Disk → S4} (hq : ContMDiff 𝓘(ℝ, Disk) (𝓡 4) ∞ q)
    (v : Disk) :
    ContMDiff 𝓘(ℝ, Disk) (𝓡 4).tangent ∞
      (fun x => (⟨q x,mfderiv 𝓘(ℝ, Disk) (𝓡 4) q x v⟩ : TangentBundle (𝓡 4) S4)) := by
  have hconst : ContMDiff 𝓘(ℝ, Disk) 𝓘(ℝ, Disk).tangent ∞
      (fun x => (⟨x,v⟩ : TangentBundle 𝓘(ℝ, Disk) Disk)) := by
    intro x
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact (hq.contMDiff_tangentMap (by simp)).comp hconst

run_cmd recordBoundary "ORIGINAL_DISK_READBACK_AND_FIXED_FIRST_COLUMN_NORMALIZATION"

private theorem smooth_matrix_product {O : Set Disk} {f g : Disk → Mat}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fun x => f x * g x) O := by
  let B := (LinearMap.mk₂ ℝ (fun A B : Mat => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap
  have hb : IsBoundedBilinearMap ℝ (fun x : Mat × Mat => x.1 * x.2) := B.isBoundedBilinearMap
  exact hb.contDiff.comp_contDiffOn (hf.prodMk hg)

private theorem smooth_matrix_entries {O : Set Disk} {f : Disk → Mat}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => f x i j) O) : ContDiffOn ℝ ∞ f O := by
  change ContDiffOn ℝ ∞ (fun x i j => f x i j) O
  exact contDiffOn_pi.2 fun i => contDiffOn_pi.2 (h i)

private abbrev matAction (A : Mat) : FiberModel →ₗ[ℂ] FiberModel := Matrix.toEuclideanLin A
private abbrev basis2 := EuclideanSpace.basisFun (Fin 2) ℂ
private abbrev Qfirst : Mat := Matrix.diagonal ![(1 : ℂ),0]

private theorem mat_action_mul (A B : Mat) (v : FiberModel) :
    matAction (A * B) v = matAction A (matAction B v) := by
  change WithLp.toLp 2 ((A * B) *ᵥ WithLp.ofLp v) =
    WithLp.toLp 2 (A *ᵥ (B *ᵥ WithLp.ofLp v))
  rw [Matrix.mulVec_mulVec]

private theorem mat_action_add (A B : Mat) (v : FiberModel) :
    matAction (A + B) v = matAction A v + matAction B v := by
  change Matrix.toEuclideanLin (A + B) v = _
  rw [map_add, LinearMap.add_apply]

private theorem mat_action_smul (c : ℂ) (A : Mat) (v : FiberModel) :
    matAction (c • A) v = c • matAction A v := by
  change Matrix.toEuclideanLin (c • A) v = _
  rw [map_smul, LinearMap.smul_apply]

private theorem mat_apply_basis (A : Mat) (i j : Fin 2) :
    matAction A (basis2 j) i = A i j := by
  change (∑ k : Fin 2, A i k * basis2 j k) = A i j
  fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

private theorem mat_apply_diagonal (eigs : Fin 2 → ℂ) (v : FiberModel) (i : Fin 2) :
    matAction (Matrix.diagonal eigs) v i = eigs i * v i := by
  change (∑ k : Fin 2, Matrix.diagonal eigs i k * v k) = _
  fin_cases i <;> simp [Matrix.diagonal_apply]

private theorem mat_read_map (f : FiberModel →ₗ[ℂ] FiberModel) :
    matAction (LinearMap.toMatrixAlgEquiv basis2.toBasis f) = f := by
  change Matrix.toEuclideanLin (LinearMap.toMatrixAlgEquiv basis2.toBasis f) = f
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLinAlgEquiv_toMatrixAlgEquiv _ _

private theorem diagonal_two_split (a b : ℂ) :
    (Matrix.diagonal ![a,b] : Mat) = (a-b) • Qfirst + b • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Qfirst]

private theorem conjugate_spectral_polynomial (a b : ℂ) (hne : a ≠ b)
    (W V : Mat) (hi : W * V = 1) :
    (a-b)⁻¹ • (W * Matrix.diagonal ![a,b] * V - b • (1 : Mat)) = W * Qfirst * V := by
  rw [diagonal_two_split, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_one,hi,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul]

private theorem chart_W_action (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (s : Frame E) (v : FiberModel) :
    matAction (chartRead E a s p) v =
      (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p
        (∑ i : Fin 2, v i • s i p) := by
  apply WithLp.ofLp_injective 2
  funext i
  change (∑ j : Fin 2, ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p
    (s j p)) i * v j) =
    ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p
      (∑ j : Fin 2, v j • s j p)) i
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem chart_V_action (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (s : Frame E) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v : E.Fiber p) (i : Fin 2) :
    matAction (readFrame s (chartFrame E a) p)
      ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p v) i =
      inner ℂ (s i p) v :=
  pair_sum (fun j => chartFrame E a j p) v (s i p) _
    (chart_coords_sum E a p hp v)

private theorem chart_diagonal_action (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (s : Frame E) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (hSum : ∀ v, (∑ i : Fin 2, inner ℂ (s i p) v • s i p) = v)
    (eigs : Fin 2 → ℂ) (d : E.Fiber p →ₗ[ℂ] E.Fiber p)
    (hd : ∀ i, d (s i p) = eigs i • s i p) (v : E.Fiber p) :
    matAction (chartRead E a s p * Matrix.diagonal eigs * readFrame s (chartFrame E a) p)
      ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p v) =
      (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p (d v) := by
  rw [mat_action_mul,mat_action_mul,chart_W_action]
  apply congrArg ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p)
  calc
    _ = ∑ i : Fin 2, inner ℂ (s i p) v • d (s i p) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mat_apply_diagonal,chart_V_action E a p s hp v i,hd,smul_smul,mul_comm]
    _ = _ := by simp only [← map_smul, ← map_sum, hSum]

private theorem chart_read_lift_cast (E : NativeSU2Bundle.{u} S4) (a : S4)
    {p p' : S4} (h : p' = p) (d : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber p') (v : E.Fiber p) :
    let t := S4LocalTwistedCharts.fundamentalChart E a;
    t.continuousLinearMapAt ℂ p
        ((Eq.mp (congrArg (fun y : S4 => E.Fiber p ≃ₗᵢ[ℂ] E.Fiber y) h) d) v) =
      t.continuousLinearMapAt ℂ p' (d v) := by
  subst p'
  rfl

run_cmd recordBoundary "SAME_CHART_FRAME_DIAGONALIZES_ACTUAL_NATIVE_LINEAR_ACTION"

set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
theorem the_original_axis_frames_give_the_literal_line_connection_curl :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let M := Matrix (Fin 2) (Fin 2) ℂ;
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd)) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
    ∀ (n : ℕ),
      let F := EuclideanSpace ℂ (Fin n);
      ∀ (J : (q : S4) → E.Fiber q →L[ℂ] F)
        (R : (q : S4) → F →L[ℂ] E.Fiber q),
        (∀ (q : S4) (v : E.Fiber q) (w : F),
          inner ℂ (J q v) w = inner ℂ v (R q w)) →
        (∀ (q : S4) (v : E.Fiber q), R q (J q v) = v) →
        (∀ a : S4,
          let e := S4LocalTwistedCharts.fundamentalChart E a;
          ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℂ] F) ∞
            (fun q => (J q).comp (e.symmL ℂ q)) e.baseSet ∧
          ContMDiffOn (𝓡 4) 𝓘(ℝ, F →L[ℂ] ASDSectors.SU2Model) ∞
            (fun q => (e.continuousLinearMapAt ℂ q).comp (R q)) e.baseSet) →
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        (∀ (σ : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (σ x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (σ p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A σ p v)) →
        let readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        ∀ (axisBivector : (p : Axis) → ⋀[ℝ]^2 (V p)) (lineCurvature : Axis → ℂ),
          (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
            axisBivector p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1]) →
          (∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
            let curv := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
              E A hA hC a (p : S4) hp (axisBivector p);
            lineCurvature p = Matrix.trace (readProj a p * curv)) →
          ∀ c : Bool,
            let X := EuclideanSpace ℝ (Fin 2);
            let emb := fun x : X => (!₂[x 0, x 1, 0, 0] : S4StereographicMetric.E4);
            let q := fun x : X => S4StereographicMetric.sphereMap c (emb x);
            let U := Metric.ball (0 : X) 2;
            let native := if c then RoundS4CyclicGeometry.chartInfinityOPH
              else RoundS4CyclicGeometry.chartZeroOPH;
            let readDisk := fun p : S4 => (!₂[native p 0, native p 1] : X);
            let W := native.source ∩ readDisk ⁻¹' U;
            let b := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : X);
            let col := fun (x v : X) => mfderiv 𝓘(ℝ, X) (𝓡 4) q x v;
            ∃ hfix : ∀ x : X, q x ∈ RoundS4CyclicGeometry.axis,
              let ax := fun x : X => (⟨q x, hfix x⟩ : Axis);
              ∃ e : Fin 2 → X → F,
                let raw := fun (i : Fin 2) (p : S4) => R p (e i (readDisk p));
                let det := fun p : S4 => E.determinant p ![raw 0 p,raw 1 p];
                let W₁ := W ∩ {p | det p ≠ 0};
                let s := fun (i : Fin 2) (p : S4) => if i = 0 then raw 0 p else (det p)⁻¹ • raw 1 p;
                let β := fun (i : Fin 2) (x : X) =>
                  inner ℂ (s 0 (q x)) (A (s 0) (q x) (col x (b i)));
                IsOpen W₁ ∧ Set.MapsTo q U W₁ ∧
                (∀ i : Fin 2, ContDiffOn ℝ ∞ (e i) U ∧
                  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
                    (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s i p)) W₁ ∧
                  ContDiffOn ℝ ∞ (β i) U) ∧
                ∀ x ∈ U,
                  s 0 (q x) = R (q x) (e 0 x) ∧
                  Orthonormal ℂ (fun i : Fin 2 => s i (q x)) ∧
                  E.determinant (q x) (fun i : Fin 2 => s i (q x)) = 1 ∧
                  proj (ax x) (s 0 (q x)) = s 0 (q x) ∧ proj (ax x) (s 1 (q x)) = 0 ∧
                  A (s 0) (q x) (col x (b 0)) = β 0 x • s 0 (q x) ∧
                  A (s 0) (q x) (col x (b 1)) = β 1 x • s 0 (q x) ∧
                  fderiv ℝ (β 1) x (b 0) - fderiv ℝ (β 0) x (b 1) =
                    (S4StereographicMetric.conformalFactor (emb x) ^ 2) • lineCurvature (ax x) := by
  intro E A hA hC S4 Axis E5 V M Adapted ν ell hPos hLt θ eigFirst eigOther lift d hEigen
    hAdapted hLift proj n F J R hAdj hLeft hRead rot hCov readProj axisBivector lineCurvature
    hBiv hCurv c X emb q U native readDisk W b col
  have hB774 :=
    S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature.the_actual_deck_generator_has_its_intrinsic_first_line_curvature
      E A hA hC ν ell hPos hLt lift hEigen hAdapted
  have hDistinct : eigFirst ≠ eigOther := hB774.1
  obtain ⟨hfix,_,e,sAxis,hAxisSmooth,hAxisFrame⟩ :=
    OriginalDeckFirstLineHasItsSameAdaptedDiskFrames.the_original_deck_first_line_has_its_same_adapted_disk_frames
      E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift n J R hAdj hLeft hRead c
  refine ⟨hfix,?_⟩
  intro ax
  refine ⟨e,?_⟩
  intro raw det W₁ s β
  have hq : ContMDiff 𝓘(ℝ, X) (𝓡 4) ∞ q :=
    (S4StereographicMetric.sphereMap_smooth c ∞).comp diskEmbedding.contDiff.contMDiff
  have hReadDiskOn : ContMDiffOn (𝓡 4) 𝓘(ℝ, X) ∞ readDisk native.source := by
    change ContMDiffOn (𝓡 4) 𝓘(ℝ, Disk) ∞ (diskReadLinear ∘ physicalChart c) (physicalChart c).source
    exact diskReadLinear.contDiff.contMDiff.comp_contMDiffOn (physicalChart_on_source c)
  have hW : IsOpen W := hReadDiskOn.continuousOn.isOpen_inter_preimage native.open_source Metric.isOpen_ball
  have hqW (x : X) (hx : x ∈ U) : q x ∈ W := by
    refine ⟨sphereMap_mem_physical_source c (emb x),?_⟩
    have hrd : readDisk (q x) = x := by
      change diskReadLinear (physicalChart c (S4StereographicMetric.sphereMap c (diskEmbedding x))) = x
      rw [physicalChart_left_read, diskRead_embedding]
    change readDisk (q x) ∈ U
    rw [hrd]
    exact hx
  have hReadValue (x : X) : readDisk (q x) = x := by
    change diskReadLinear (physicalChart c (S4StereographicMetric.sphereMap c (diskEmbedding x))) = x
    rw [physicalChart_left_read,diskRead_embedding]
  have he (i : Fin 2) : ContDiffOn ℝ ∞ (e i) U := (hAxisSmooth i).1
  have hRaw (i : Fin 2) : SmoothSection E W (raw i) :=
    same_native_readback_smooth E n R (fun a => (hRead a).2) hW
      ((he i).contMDiffOn.comp (hReadDiskOn.mono inter_subset_left) (fun _ hp => hp.2))
  have hDet : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ det W :=
    (OriginalNativeUnitaryFrameNormalizesItsOwnDeterminant.the_same_native_hermitian_pair_and_determinant_are_smooth_on_open
      E W (raw 0) (raw 1) hW (hRaw 0) (hRaw 1)).2
  have hW₁ : IsOpen W₁ := hDet.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
  have hRawVal (x : X) (hx : x ∈ U) (i : Fin 2) : raw i (q x) = sAxis i x := by
    change R (q x) (e i (readDisk (q x))) = sAxis i x
    rw [hReadValue]
    exact ((hAxisFrame x hx).2.1 i).2.symm
  have hNormalized (x : X) (hx : x ∈ U) :
      ‖det (q x)‖ = 1 ∧ Orthonormal ℂ (fun i : Fin 2 => s i (q x)) ∧
      E.determinant (q x) (fun i : Fin 2 => s i (q x)) = 1 ∧
      ∀ z : E.Fiber (q x), (∑ i : Fin 2, inner ℂ (s i (q x)) z • s i (q x)) = z := by
    have hRawON : Orthonormal ℂ (![raw 0 (q x), raw 1 (q x)] : Fin 2 → E.Fiber (q x)) := by
      have hEq : (![raw 0 (q x),raw 1 (q x)] : Fin 2 → E.Fiber (q x)) = fun i => sAxis i x := by
        funext i
        fin_cases i
        · exact hRawVal x hx 0
        · exact hRawVal x hx 1
      rw [hEq]
      exact (hAxisFrame x hx).2.2.2.2.1
    have hsEq : (fun i : Fin 2 => s i (q x)) = ![raw 0 (q x),(det (q x))⁻¹ • raw 1 (q x)] := by
      funext i
      fin_cases i <;> simp [s]
    rw [hsEq]
    exact normalized_pointwise E (q x) (raw 0 (q x)) (raw 1 (q x)) hRawON
  have hMap (x : X) (hx : x ∈ U) : q x ∈ W₁ := by
    refine ⟨hqW x hx,?_⟩
    intro hZero
    have hn := (hNormalized x hx).1
    simp [hZero] at hn
  have hS0Fun : s 0 = raw 0 := by
    funext p
    simp [s]
  have hS1Fun : s 1 = (fun p => (det p)⁻¹ • raw 1 p) := by
    funext p
    simp [s]
  have hSmooth (i : Fin 2) : SmoothSection E W₁ (s i) := by
    fin_cases i
    · change SmoothSection E W₁ (s 0)
      rw [hS0Fun]
      exact (hRaw 0).mono inter_subset_left
    · change SmoothSection E W₁ (s 1)
      rw [hS1Fun]
      intro p hp
      have hAt := (hDet p hp.1).contMDiffAt (hW.mem_nhds hp.1)
      have hInv := (contDiffAt_inv ℝ (show det p ≠ 0 from hp.2)).contMDiffAt.comp p hAt
      have hR := ((hRaw 1) p hp.1).contMDiffAt (hW.mem_nhds hp.1)
      exact (complex_section_smul_at E (fun p => (det p)⁻¹) (raw 1) p hInv hR).contMDiffWithinAt
  have hLine (x : X) (hx : x ∈ U) :
      proj (ax x) (s 0 (q x)) = s 0 (q x) ∧ proj (ax x) (s 1 (q x)) = 0 := by
    have h := hAxisFrame x hx
    have h0 : proj (ax x) (sAxis 0 x) = sAxis 0 x := h.2.2.2.2.2.1
    have h1 : proj (ax x) (sAxis 1 x) = 0 := h.2.2.2.2.2.2.1
    constructor
    · rw [hS0Fun, hRawVal x hx 0]
      exact h0
    · rw [hS1Fun]
      change proj (ax x) ((det (q x))⁻¹ • raw 1 (q x)) = 0
      rw [map_smul,hRawVal x hx 1,h1,smul_zero]
  have hEigenFrame (x : X) (hx : x ∈ U) (i : Fin 2) :
      d (ax x) (s i (q x)) = (![eigFirst,eigOther] : Fin 2 → ℂ) i • s i (q x) := by
    fin_cases i
    · have hr : s 0 (q x) ∈ LinearMap.range (proj (ax x)) :=
        ⟨s 0 (q x),(hLine x hx).1⟩
      rw [(hB774.2.1 (ax x)).2.1] at hr
      apply sub_eq_zero.mp
      exact LinearMap.mem_ker.mp hr
    · have h := (hLine x hx).2
      have h' : (eigFirst-eigOther)⁻¹ • (d (ax x) (s 1 (q x)) - eigOther • s 1 (q x)) = 0 := by
        rw [smul_sub,smul_smul]
        exact h
      exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left (inv_ne_zero (sub_ne_zero.mpr hDistinct)))
  have hβSmooth (i : Fin 2) : ContDiffOn ℝ ∞ (β i) U := by
    have hCoef :=
      (OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
        E A hA hC).1 W₁ s hW₁ hSmooth 0 0
    have hcol := disk_columns_smooth hq (b i)
    exact (hCoef.comp hcol.contMDiffOn (fun x hx => hMap x hx)).contDiffOn
  run_tac do liftM (recordBoundary "ACTUAL_NORMALIZED_FRAME_AND_SMOOTH_NATIVE_BETA")
  refine ⟨hW₁,hMap,fun i => ⟨he i,hSmooth i,hβSmooth i⟩,?_⟩
  intro x hx
  let a := q x
  let t := S4LocalTwistedCharts.fundamentalChart E a
  have hp : q x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt FiberModel E.Fiber (q x)
  let O := U ∩ q ⁻¹' t.baseSet
  let H := W₁ ∩ t.baseSet
  have hO : IsOpen O := Metric.isOpen_ball.inter (t.open_baseSet.preimage hq.continuous)
  have hH : IsOpen H := hW₁.inter t.open_baseSet
  have hxO : x ∈ O := ⟨hx,hp⟩
  have hToH : Set.MapsTo q O H := fun y hy => ⟨hMap y hy.1,hy.2⟩
  let Wm : X → Mat := chartRead E a s ∘ q
  let Vm : X → Mat := readFrame s (chartFrame E a) ∘ q
  have hCoord (j : Fin 2) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, FiberModel) ∞ (fun p => t.continuousLinearMapAt ℂ p (s j p)) H := by
    intro p hp'
    exact (chart_read_smooth_at E a p hp'.2 (s j)
      ((hSmooth j p hp'.1).contMDiffAt (hW₁.mem_nhds hp'.1))).contMDiffWithinAt
  have hWm : ContDiffOn ℝ ∞ Wm O := by
    apply smooth_matrix_entries
    intro i j
    let L := (EuclideanSpace.proj i : FiberModel →L[ℂ] ℂ).restrictScalars ℝ
    exact L.contDiff.comp_contDiffOn (((hCoord j).comp hq.contMDiffOn hToH).contDiffOn)
  have hVm : ContDiffOn ℝ ∞ Vm O := by
    apply smooth_matrix_entries
    intro i j
    have hv := smooth_pair E H hH (s i) (chartFrame E a j) ((hSmooth i).mono inter_subset_left)
      ((chart_frame_smooth E a j).mono inter_subset_right)
    exact (hv.comp hq.contMDiffOn hToH).contDiffOn
  have hInv (y : X) (hy : y ∈ O) : Vm y * Wm y = 1 ∧ Wm y * Vm y = 1 :=
    chart_products E a (q y) s hy.2 (hNormalized y hy.1).2.1 (hNormalized y hy.1).2.2.2
  let D : X → Mat := fun y => Wm y * Matrix.diagonal ![eigFirst,eigOther] * Vm y
  have hD : ContDiffOn ℝ ∞ D O :=
    smooth_matrix_product (smooth_matrix_product hWm contDiffOn_const) hVm
  have hDAct (y : X) (hy : y ∈ O) (v : E.Fiber (q y)) :
      matAction (D y) (t.continuousLinearMapAt ℂ (q y) v) =
        t.continuousLinearMapAt ℂ (rot (q y)) (lift (q y) v) := by
    calc
      _ = t.continuousLinearMapAt ℂ (q y) (d (ax y) v) :=
        chart_diagonal_action E a (q y) s hy.2 (hNormalized y hy.1).2.2.2
          ![eigFirst,eigOther] (d (ax y)).toLinearEquiv.toLinearMap (hEigenFrame y hy.1) v
      _ = _ := chart_read_lift_cast E a (RoundS4CyclicGeometry.axis_fixed θ (q y) (hfix y)) (lift (q y)) v
  let Pm : X → Mat := fun y => (eigFirst-eigOther)⁻¹ • (D y - eigOther • (1 : Mat))
  have hPm : ContDiffOn ℝ ∞ Pm O := ((hD.sub contDiffOn_const).const_smul (eigFirst-eigOther)⁻¹)
  have hConj (y : X) (hy : y ∈ O) : Pm y = Wm y * Qfirst * Vm y :=
    conjugate_spectral_polynomial eigFirst eigOther hDistinct (Wm y) (Vm y) (hInv y hy).2
  have hParallel :=
    S4OriginalFirstLineIsParallelOnItsPhysicalDisks.the_original_first_line_is_parallel_on_its_physical_disks
      E A a c ν ell hPos hLt lift O D hO (fun _ hy => hy.2) hD hDAct
      (RoundS4CyclicGeometry.sphereRotate_smooth θ) hC hCov
  obtain ⟨_,hpFix,_,hProjAction,hPar⟩ := hParallel
  let Γ : Fin 2 → X → Mat := fun i y =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q y) (col y (b i))
  have hArea :=
    S4OriginalFixedAxisCurvatureInItsOrientedDisks.the_original_fixed_axis_curvature_pulls_back_with_its_exact_area_factor
      E A hA hC a c
  have hΓ (i : Fin 2) : ContDiffOn ℝ ∞ (Γ i) O := (hArea.2.1 i).mono inter_subset_right
  have hPar' (y : X) (hy : y ∈ O) (i : Fin 2) :
      fderiv ℝ Pm y (b i) = Pm y * Γ i y - Γ i y * Pm y :=
    (hPar y hy (b i)).2.1
  have hReadProj : Pm x = readProj a (ax x) := by
    apply (Matrix.toEuclideanLin : Mat ≃ₗ[ℂ] FiberModel →ₗ[ℂ] FiberModel).injective
    apply LinearMap.ext
    intro v
    let u := t.symmL ℂ (q x) v
    have hu : t.continuousLinearMapAt ℂ (q x) u = v :=
      t.continuousLinearMapAt_symmL hp v
    have h :=
      hProjAction x hxO u
    change matAction (Pm x) (t.continuousLinearMapAt ℂ (q x) u) =
      t.continuousLinearMapAt ℂ (q x)
        ((eigFirst-eigOther)⁻¹ • (d (ax x) u - eigOther • u)) at h
    rw [hu,smul_sub,smul_smul] at h
    change matAction (Pm x) v =
      matAction (LinearMap.toMatrixAlgEquiv basis2.toBasis
        ((t.continuousLinearMapAt ℂ (q x)).toLinearMap.comp
          ((proj (ax x)).comp (t.symmL ℂ (q x)).toLinearMap))) v
    rw [mat_read_map]
    exact h
  run_tac do liftM (recordBoundary "ACTUAL_DECK_MATRIX_IN_FIXED_FRAME_AND_SAME_B778_PROJECTOR")
  let Em : X → Mat := fun y => Wm y * Qfirst
  let Rm : X → Mat := fun y => Qfirst * Vm y
  let cov (i : Fin 2) (y : X) := fderiv ℝ Em y (b i) + Γ i y * Em y
  let βm (i : Fin 2) (y : X) := (Rm y * cov i y) 0 0
  let Ω (y : X) := fderiv ℝ (Γ 1) y (b 0) - fderiv ℝ (Γ 0) y (b 1) +
     Γ 0 y * Γ 1 y - Γ 1 y * Γ 0 y
  have hB779 :=
    OriginalFirstLineCurvatureIsTheCurlOfItsDiskConnection.the_first_line_curvature_is_the_curl_of_its_disk_connection
      O Γ Pm Wm Vm hO hΓ hPm hWm hVm
      (fun y hy => ⟨(hInv y hy).1,(hInv y hy).2,hConj y hy⟩) hPar'
  let u := fun p : S4 => t.continuousLinearMapAt ℂ p (s 0 p)
  have hEm : ContDiffOn ℝ ∞ Em O := smooth_matrix_product hWm contDiffOn_const
  have hFirstCol (y : X) : matAction (Em y) (basis2 0) = u (q y) := by
    apply WithLp.ofLp_injective 2
    funext j
    change matAction (Em y) (basis2 0) j = u (q y) j
    rw [mat_apply_basis]
    simp [Em,Qfirst,Wm,chartRead,u,t,Matrix.mul_diagonal]
  have hCoordA (i : Fin 2) (y : X) (hy : y ∈ O) :
      matAction (cov i y) (basis2 0) =
        t.continuousLinearMapAt ℂ (q y) (A (s 0) (q y) (col y (b i))) := by
    have hyH := hToH hy
    have hEq :=
      S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion
        E A hC a H hH inter_subset_right (s 0) ((hSmooth 0).mono inter_subset_left) (q y) hyH (col y (b i))
    have hUd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, FiberModel) u (q y) :=
      (((hCoord 0) (q y) hyH).contMDiffAt (hH.mem_nhds hyH)).mdifferentiableAt (by simp)
    have hChain := mvfderiv_comp_apply y hUd (hq.contMDiffAt.mdifferentiableAt (by simp)) (b i)
    rw [mvfderiv_eq_fderiv] at hChain
    change fderiv ℝ (u ∘ q) y (b i) = mvfderiv (𝓡 4) u (q y) (col y (b i)) at hChain
    have hDer := matrixDerivative
      (((hEm y hy).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)) (basis2 0)
      (z := y) (w := b i)
    rw [show (fun z => matAction (Em z) (basis2 0)) = u ∘ q from funext hFirstCol] at hDer
    calc
      _ = fderiv ℝ (u ∘ q) y (b i) + matAction (Γ i y) (u (q y)) := by
        change matAction (fderiv ℝ Em y (b i) + Γ i y * Em y) (basis2 0) = _
        rw [mat_action_add,mat_action_mul,hFirstCol,← hDer]
      _ = _ := by rw [hChain]; exact hEq.symm
  have hβval (i : Fin 2) (y : X) (hy : y ∈ O) : β i y = βm i y := by
    let v := A (s 0) (q y) (col y (b i))
    calc
      _ = matAction (Vm y) (t.continuousLinearMapAt ℂ (q y) v) 0 :=
        (chart_V_action E a (q y) s hy.2 v 0).symm
      _ = matAction (Vm y * cov i y) (basis2 0) 0 := by rw [mat_action_mul,hCoordA i y hy]
      _ = _ := by
        rw [mat_apply_basis]
        simp [βm,Rm,Qfirst,mul_assoc,Matrix.diagonal_mul]
  have hAline (i : Fin 2) : A (s 0) (q x) (col x (b i)) = β i x • s 0 (q x) := by
    apply (Function.LeftInverse.injective
      (fun v => t.symmL_continuousLinearMapAt (R := ℂ) hp v) :
        Function.Injective (t.continuousLinearMapAt ℂ (q x)))
    have hLineMat : cov i x = βm i x • Em x := (hB779.2.1 x hxO).1 i
    rw [← hCoordA i x hxO, hLineMat, mat_action_smul, hFirstCol,
      map_smul, hβval i x hxO]
  have hβGerm (i : Fin 2) : β i =ᶠ[𝓝 x] βm i := by
    filter_upwards [hO.mem_nhds hxO] with y hy
    exact hβval i y hy
  have hCurl : fderiv ℝ (β 1) x (b 0) - fderiv ℝ (β 0) x (b 1) = Matrix.trace (Pm x * Ω x) := by
    rw [(hβGerm 1).fderiv_eq, (hβGerm 0).fderiv_eq]
    exact (hB779.2.1 x hxO).2
  obtain ⟨_,_,B,hOri,hOrth,h₂,h₃,_,_,hScale⟩ := hArea.2.2 x hp
  have hB : Adapted (ax x) B := ⟨hOri,hOrth,h₂,h₃⟩
  have hCurlScaled :
      fderiv ℝ (β 1) x (b 0) - fderiv ℝ (β 0) x (b 1) =
        (S4StereographicMetric.conformalFactor (emb x) ^ 2) • lineCurvature (ax x) := by
    rw [hCurl]
    refine (hScale (Pm x)).trans ?_
    rw [hReadProj,← hBiv (ax x) B hB,← hCurv a (ax x) hp]
  have hs0 : s 0 (q x) = R (q x) (e 0 x) := by
    rw [hS0Fun]
    change R (q x) (e 0 (readDisk (q x))) = _
    rw [hReadValue]
  exact ⟨hs0,(hNormalized x hx).2.1,(hNormalized x hx).2.2.1,
    (hLine x hx).1,(hLine x hx).2,hAline 0,hAline 1,hCurlScaled⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAxisFramesGiveTheLiteralLineConnectionCurl
