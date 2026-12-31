import KnotHolonomy.ProofExecution20261113.S4SameUnitaryHeatColumnsInAmbientTensorBasis
import KnotHolonomy.ProofExecution20261113.S4SameHeatFrameSplitsIntoAmbientSpinAndFundamentalConnection

noncomputable section
open Bundle Manifold
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNormalHeatFrameAndItsActualConnection

universe u


private abbrev Sphere4 := S4StereographicMetric.S4
private abbrev SpinIdx := Fin 2 ⊕ Fin 2
private abbrev SpinMat := Matrix SpinIdx SpinIdx ℂ
private abbrev GaugeMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev HeatIdx := SpinIdx × Fin 2
private abbrev HeatMat := Matrix HeatIdx HeatIdx ℂ
private abbrev Heat := EuclideanSpace ℂ HeatIdx
private abbrev Gauge := ASDSectors.SU2Model
private abbrev Spin := EuclideanSpace ℂ SpinIdx
private abbrev NormalPair := E4 × E4

local instance gaugeChartedSpace : ChartedSpace (Matrix (Fin 2) (Fin 2) ℂ)
    (Matrix (Fin 2) (Fin 2) ℂ) := chartedSpaceSelf _

private def logBoundary (label : String) : IO Unit := do
  let msg := s!"B755:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn msg
  err.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_78edeb22e938_B755_BOUNDARIES.log" .append (fun out => out.putStrLn msg)

run_cmd logBoundary "BEGIN"

private theorem original_ambient_pullback (c : Bool) {Ω : Set NormalPair} (hΩ : IsOpen Ω)
    (F : NormalPair → E4) (N : NormalPair → Sphere4)
    (hF : ContDiffOn ℝ ∞ F Ω)
    (hEq : ∀ z ∈ Ω, sphereMap c (F z) = N z) :
    ContDiffOn ℝ ∞ (fun z => (N z : E5)) Ω ∧
    ∀ z ∈ Ω, ∀ v : NormalPair,
      fderiv ℝ (fun z => (N z : E5)) z v =
        ambientDerivative c (F z) (fderiv ℝ F z v) := by
  have hSigma : ContDiff ℝ ∞ (S4StereographicMetric.sigma c) := by
    have hι : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : Sphere4 → E5) := contMDiff_coe_sphere
    exact (hι.comp (sphereMap_smooth c ∞)).contDiff
  have hCongr : EqOn (fun z => (N z : E5)) (S4StereographicMetric.sigma c ∘ F) Ω := by
    intro z hz
    exact congrArg Subtype.val (hEq z hz).symm
  refine ⟨(hSigma.comp_contDiffOn hF).congr hCongr, ?_⟩
  intro z hz v
  have he : (fun z => (N z : E5)) =ᶠ[𝓝 z] (S4StereographicMetric.sigma c ∘ F) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact hCongr hw
  have hfAt : DifferentiableAt ℝ F z :=
    ((hF z hz).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  rw [he.fderiv_eq, fderiv_comp z (hSigma.differentiable (by simp) (F z)) hfAt]
  rfl

private theorem first_slot_deriv (f : NormalPair → E5) (z : NormalPair) (v : E4)
    (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ f z (v, (0 : E4)) = fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 v := by
  rcases z with ⟨x,y⟩
  have hg : HasFDerivAt (fun t : E4 => (t,y)) (ContinuousLinearMap.inl ℝ E4 E4) x :=
    hasFDerivAt_prodMk_left x y
  have hf' : HasFDerivAt f (fderiv ℝ f (x,y)) ((fun t : E4 => (t,y)) x) := hf.hasFDerivAt
  have h := hf'.comp x hg
  exact (congrArg (fun T : E4 →L[ℝ] E5 => T v) h.fderiv).symm

private theorem stereo_tangent_pullback_smooth (c : Bool) {Ω : Set NormalPair}
    {F v : NormalPair → E4} (hF : ContDiffOn ℝ ∞ F Ω) (hv : ContDiffOn ℝ ∞ v Ω) :
    ContMDiffOn 𝓘(ℝ, NormalPair) (𝓡 4).tangent ∞
      (fun z => (⟨sphereMap c (F z), nativeTangent c (F z) (v z)⟩ :
        TangentBundle (𝓡 4) Sphere4)) Ω := by
  let I := 𝓘(ℝ, E4)
  let pair : NormalPair → ModelProd E4 E4 := fun z => (F z, v z)
  have hPair : ContMDiffOn 𝓘(ℝ, NormalPair) I.tangent ∞ pair Ω := by
    rw [show I.tangent = 𝓘(ℝ, E4 × E4) from modelWithCornersSelf_prod.symm]
    exact (hF.prodMk hv).contMDiffOn
  have hT := (sphereMap_smooth c ∞).contMDiff_tangentMap (m := ∞) (by simp)
  exact hT.comp_contMDiffOn
    ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := I) (n := ∞)).comp_contMDiffOn hPair)

private theorem tangent_total_value (c : Bool) (x v : E4) (q : Sphere4)
    (hq : sphereMap c x = q) (d : E5) (hd : d = ambientDerivative c x v) :
    (⟨q, S4NativeProjectedConnection.tangentProjection q d⟩ : TangentBundle (𝓡 4) Sphere4) =
      ⟨sphereMap c x, nativeTangent c x v⟩ := by
  subst q
  rw [hd]
  have hCol : S4OutwardNativeOrientation.ambientColumn (sphereMap c x)
      (nativeTangent c x v) = ambientDerivative c x v :=
    (native_metric c x v v).1
  rw [← hCol, S4NativeProjectedConnection.projection_values.2]

run_cmd logBoundary "EXACT_AMBIENT_AND_SLICED_TANGENT"

private def cliffordCLM : E5 →L[ℝ] SpinMat :=
  (show E5 →ₗ[ℝ] SpinMat from
    { toFun := S4AmbientClifford.G
      map_add' := by
        intro x y
        simp [S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        simp [S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ext j k
        simp [Complex.real_smul, Complex.ofReal_mul] }).toContinuousLinearMap

private def kronCLM : SpinMat →L[ℝ] GaugeMat →L[ℝ] HeatMat :=
  (Matrix.kroneckerBilinear (R := ℝ) (α := ℂ) :
    SpinMat →ₗ[ℝ] GaugeMat →ₗ[ℝ] HeatMat).toContinuousBilinearMap

private theorem spin_form_smooth {Ω : Set NormalPair} (P Q : NormalPair → E5)
    (hp : ContDiffOn ℝ ∞ P Ω) (hq : ContDiffOn ℝ ∞ Q Ω) :
    ContDiffOn ℝ ∞
      (fun z => (1 / 2 : ℂ) • (S4AmbientClifford.G (P z) * S4AmbientClifford.G (Q z))) Ω := by
  have hp' : ContDiffOn ℝ ∞ (fun z => S4AmbientClifford.G (P z)) Ω :=
    cliffordCLM.contDiff.comp_contDiffOn hp
  have hq' : ContDiffOn ℝ ∞ (fun z => S4AmbientClifford.G (Q z)) Ω :=
    cliffordCLM.contDiff.comp_contDiffOn hq
  have hm : ContDiffOn ℝ ∞ (fun z => S4AmbientClifford.G (P z) * S4AmbientClifford.G (Q z)) Ω := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    apply ContDiffOn.sum
    intro k _
    exact ((contDiffOn_pi.mp ((contDiffOn_pi.mp hp') i)) k).mul
      ((contDiffOn_pi.mp ((contDiffOn_pi.mp hq') k)) j)
  exact ContDiffOn.const_smul (1 / 2 : ℂ) hm

private theorem kron_form_smooth {Ω : Set NormalPair} (S : NormalPair → SpinMat)
    (K : NormalPair → GaugeMat) (hs : ContDiffOn ℝ ∞ S Ω) (hk : ContDiffOn ℝ ∞ K Ω) :
    ContDiffOn ℝ ∞
      (fun z => Matrix.kronecker (S z) (1 : GaugeMat) + Matrix.kronecker (1 : SpinMat) (K z)) Ω := by
  exact ((kronCLM.contDiff.comp_contDiffOn hs).clm_apply contDiffOn_const).add
    ((kronCLM (1 : SpinMat)).contDiff.comp_contDiffOn hk)

private theorem same_tangent_matrix_form (E : ASDSectors.NativeSU2Bundle.{u} Sphere4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (b : Sphere4)
    {t w : TangentBundle (𝓡 4) Sphere4} (h : t = w) :
    Matrix.kronecker (S4GrassmannConnection.connectionForm t.proj t.snd) (1 : GaugeMat) +
      Matrix.kronecker (1 : SpinMat)
        (S4FundamentalConnectionCoordinates.fundamentalGamma E A b t.proj t.snd) =
    Matrix.kronecker (S4GrassmannConnection.connectionForm w.proj w.snd) (1 : GaugeMat) +
      Matrix.kronecker (1 : SpinMat)
        (S4FundamentalConnectionCoordinates.fundamentalGamma E A b w.proj w.snd) := by
  cases h
  rfl

private theorem tensor_connection_action (rT : Spin ⊗[ℂ] Gauge ≃ₗ[ℂ] Heat)
    (hk : ∀ (S : SpinMat) (K : GaugeMat) (v : Spin ⊗[ℂ] Gauge),
      rT (TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin K) v) =
        Matrix.toEuclideanLin (Matrix.kronecker S K) (rT v))
    (S : SpinMat) (K : GaugeMat) (v : Heat) :
    rT.toLinearMap
      (((TensorProduct.map (Matrix.toEuclideanLin S) LinearMap.id) +
        TensorProduct.map LinearMap.id (S4NativeSpinBundles.matrixActionComplex K).toLinearMap).comp
          rT.symm.toLinearMap v) =
      Matrix.toEuclideanLin (Matrix.kronecker S (1 : GaugeMat) +
        Matrix.kronecker (1 : SpinMat) K) v := by
  let w := rT.symm v
  have hSpin := hk S 1 w
  have hGauge := hk 1 K w
  change rT (TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toLpLin 2 2 (1 : GaugeMat)) w) = _ at hSpin
  change rT (TensorProduct.map (Matrix.toLpLin 2 2 (1 : SpinMat)) (Matrix.toEuclideanLin K) w) = _ at hGauge
  rw [Matrix.toLpLin_one, show rT w = v from rT.apply_symm_apply v] at hSpin hGauge
  change rT (TensorProduct.map (Matrix.toEuclideanLin S) LinearMap.id w +
      TensorProduct.map LinearMap.id (Matrix.toEuclideanLin K) w) = _
  rw [map_add, hSpin, hGauge, map_add, LinearMap.add_apply]

private def nativeDirection (c : Bool) (x : E4) : E4 →ₗ[ℝ] TangentSpace (𝓡 4) (sphereMap c x) :=
  (mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x).toLinearMap.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearMap

private def readColumns {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (cols : Fin 2 × Fin 2 → F) : F →ₗ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  (WithLp.linearEquiv 2 ℂ ((Fin 2 × Fin 2) → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi (fun j => (innerSL ℂ (cols j)).toLinearMap))

private theorem basis_apply {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E4 →ₗ[ℝ] F) (v : E4) :
    L v = ∑ i : Fin 4, v i • L (S4StereographicMetric.basis i) := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hb : (∑ i : Fin 4, v i • S4StereographicMetric.basis i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis] using h
  calc
    _ = L (∑ i : Fin 4, v i • S4StereographicMetric.basis i) := congrArg L hb.symm
    _ = _ := by simp only [map_sum, map_smul]

private theorem mixed_sum (v : E4) (a : EuclideanSpace ℂ (Fin 2 × Fin 2))
    (d : Fin 4 → Fin 2 × Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (∑ j, a j • (∑ i : Fin 4, v i • d i j)) =
      ∑ i : Fin 4, v i • (∑ j, a j • d i j) := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  exact smul_comm (a j) (v i) (d i j)

private theorem pair_coordinates {C F : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (v : F) :
    ∃ x y : C, Xi (WithLp.toLp 2 (x,y)) = v := by
  let w := WithLp.ofLp (Xi.symm v)
  refine ⟨w.1, w.2, ?_⟩
  change Xi (WithLp.toLp 2 (WithLp.ofLp (Xi.symm v))) = v
  rw [WithLp.toLp_ofLp, Xi.apply_symm_apply]

run_cmd logBoundary "REAL_SMOOTH_MATRIX_FORM_AND_ORDERED_COLUMNS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 5000000 in
theorem the_same_original_normal_heat_chart_has_its_actual_spin_gauge_frame :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
  ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
  ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
    A (fun q => f q • s q) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
∀ (a b : S4StereographicMetric.S4) (c : Bool),
let p := S4StereographicMetric.sphereMap c;
let O := p ⁻¹' (S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.minusBase E a b);
let B := Fin 2 × Fin 2;
let I := (Fin 2 ⊕ Fin 2) × Fin 2;
let C := EuclideanSpace ℂ B;
let Pair := WithLp 2 (C × C);
let F₈ := EuclideanSpace ℂ (Fin 8);
let H := EuclideanSpace ℂ I;
let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
  (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)));
let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx);
let e := S4LocalTwistedCharts.fundamentalChart E b;
let phi := fun (q : S4StereographicMetric.S4) => (e.continuousLinearMapAt ℂ q).toLinearMap;
let V := H4 ⊗[ℂ] ASDSectors.SU2Model;
let tBasis : Basis I ℂ V := (EuclideanSpace.basisFun (Fin 2 ⊕ Fin 2) ℂ).toBasis.tensorProduct
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis;
let hBasis := (EuclideanSpace.basisFun I ℂ).toBasis;
let rT : V ≃ₗ[ℂ] H := tBasis.equiv hBasis (Equiv.refl I);
let eP := fun (q : S4StereographicMetric.S4) =>
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus q)).subtype (phi q);
let eM := fun (q : S4StereographicMetric.S4) =>
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus q)).subtype (phi q);
let cp := fun (j : B) (q : S4StereographicMetric.S4) =>
  ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q);
let cm := fun (j : B) (q : S4StereographicMetric.S4) =>
  ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q);
let rdP := fun (q : S4StereographicMetric.S4) (z : TwistedPlus E q) =>
  (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C);
let rdM := fun (q : S4StereographicMetric.S4) (z : TwistedMinus E q) =>
  (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C);
let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let Z := E4 × E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let M := S4AmbientClifford.M;
let W := Matrix I I ℂ;
let M₈ := F₈ →L[ℂ] F₈;
let b₀ := S4StereographicMetric.basis;
let Yvec := fun (i : Fin 4) (x : E4) => S4StereographicMetric.nativeTangent c x (b₀ i);
let γP := fun (i : Fin 4) (j : B) (x : E4) =>
  rdP (p x) (DP (cp j) (p x) (Yvec i x));
let γM := fun (i : Fin 4) (j : B) (x : E4) =>
  rdM (p x) (DM (cm j) (p x) (Yvec i x));
∀ (Ω : Set Z) (N : Z → S4StereographicMetric.S4), IsOpen Ω →
  let physicalRead := fun q : S4StereographicMetric.S4 =>
    if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q;
  let F := fun z : Z => physicalRead (N z);
  ContDiffOn ℝ ∞ F Ω →
  (∀ z ∈ Ω, F z ∈ O ∧ p (F z) = N z) →
  ∀ (Γ : Fin 4 → Z → M₈),
    (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : Pair,
      let v := WithLp.ofLp u;
      let h := fderiv ℝ F z (b₀ i, (0 : E4));
      Γ i z (Xi u) = Xi (WithLp.toLp 2
        (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
         ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z))))) →
  let dN := fun (i : Fin 4) (z : Z) => fderiv ℝ (fun w : Z => (N w : E5)) z (b₀ i, (0 : E4));
  let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (dN i z);
  let Γg := fun (i : Fin 4) (z : Z) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A b (N z) (tN i z);
  let Λ : Fin 4 → Z → W := fun i z => Matrix.kronecker
    (S4GrassmannConnection.connectionForm (N z) (tN i z)) (1 : K) +
      Matrix.kronecker (1 : M) (Γg i z);
  let frameValue := fun (z : Z) (v w : C) => rT
    (eP (N z) (∑ j : B, v j • cp j (N z)) + eM (N z) (∑ j : B, w j • cm j (N z)));
  ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) Ω ∧
  (∀ (i : Fin 4) z, z ∈ Ω →
    dN i z = fderiv ℝ (fun t : E4 => (N (t,z.2) : E5)) z.1 (b₀ i) ∧
      inner ℝ (N z : E5) (dN i z) = 0) ∧
  (∀ i, ContDiffOn ℝ ∞ (Γg i) Ω) ∧ (∀ i, ContDiffOn ℝ ∞ (Λ i) Ω) ∧
  ∃ (J : Z → F₈ →L[ℂ] H) (Jinv : Z → H →L[ℂ] F₈),
    ContDiffOn ℝ ∞ J Ω ∧ ContDiffOn ℝ ∞ Jinv Ω ∧
    (∀ z ∈ Ω, ∀ v : F₈, Jinv z (J z v) = v) ∧
    (∀ z ∈ Ω, ∀ v : H, J z (Jinv z v) = v) ∧
    (∀ z ∈ Ω, ∃ Jy : F₈ ≃L[ℂ] H, Jy.toContinuousLinearMap = J z ∧
      Jy.symm.toContinuousLinearMap = Jinv z) ∧
    (∀ z ∈ Ω, ∀ v w : C, J z (Xi (WithLp.toLp 2 (v,w))) = frameValue z v w) ∧
    ∀ z ∈ Ω, ∀ (i : Fin 4) (v : F₈),
      (fderiv ℝ J z (b₀ i, (0 : E4))) v + Matrix.toEuclideanLin (Λ i z) (J z v) = J z (Γ i z v)
:= by

  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeib a b c p O B I C Pair F₈ H idx Xi e phi V tBasis hBasis rT
    eP eM cp cm rdP rdM DP DM Z K M W M₈ b₀ Yvec γP γM Ω N hΩ physicalRead F hF hImage
    Γ hΓ dN tN Γg Λ frameValue
  have hO : IsOpen O :=
    ((S4LocalTwistedCharts.plus_base_open E a b).inter
      (S4LocalTwistedCharts.minus_base_open E a b)).preimage (sphereMap_smooth c ∞).continuous
  have hGaugeBase (x : E4) (hx : x ∈ O) : p x ∈ e.baseSet := hx.1.2
  let dF (i : Fin 4) (z : Z) := fderiv ℝ F z (b₀ i, (0 : E4))
  obtain ⟨hNSmooth, hDerivative⟩ :=
    original_ambient_pullback c hΩ F N hF (fun z hz => (hImage z hz).2)
  have hDFSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (dF i) Ω :=
    (hF.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hDNSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (dN i) Ω :=
    (hNSmooth.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hDN (i : Fin 4) (z : Z) (hz : z ∈ Ω) :
      dN i z = ambientDerivative c (F z) (dF i z) := hDerivative z hz _
  have hPerp (i : Fin 4) (z : Z) (hz : z ∈ Ω) : inner ℝ (N z : E5) (dN i z) = 0 := by
    rw [hDN i z hz, ← (hImage z hz).2]
    exact (native_metric c (F z) (dF i z) (dF i z)).2.1
  have hSlice (i : Fin 4) (z : Z) (hz : z ∈ Ω) :
      dN i z = fderiv ℝ (fun t : E4 => (N (t,z.2) : E5)) z.1 (b₀ i) ∧
        inner ℝ (N z : E5) (dN i z) = 0 := by
    have hNA : DifferentiableAt ℝ (fun z : Z => (N z : E5)) z :=
      ((hNSmooth z hz).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    exact ⟨first_slot_deriv (fun z : Z => (N z : E5)) z (b₀ i) hNA, hPerp i z hz⟩
  let tangent (i : Fin 4) (z : Z) := (⟨N z, tN i z⟩ : TangentBundle (𝓡 4) Sphere4)
  have hTangent (i : Fin 4) (z : Z) (hz : z ∈ Ω) :
      tangent i z = ⟨p (F z), nativeTangent c (F z) (dF i z)⟩ :=
    tangent_total_value c (F z) (dF i z) (N z) (hImage z hz).2 (dN i z) (hDN i z hz)
  have hTangentSmooth (i : Fin 4) :
      ContMDiffOn 𝓘(ℝ, Z) (𝓡 4).tangent ∞ (tangent i) Ω :=
    (stereo_tangent_pullback_smooth c hF (hDFSmooth i)).congr (fun z hz => hTangent i z hz)
  have hΓSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (Γg i) Ω := by
    have hm : MapsTo (tangent i) Ω
        ((fun t : TangentBundle (𝓡 4) Sphere4 => t.proj) ⁻¹' e.baseSet) := by
      intro z hz
      change N z ∈ e.baseSet
      rw [← (hImage z hz).2]
      exact hGaugeBase (F z) (hImage z hz).1
    have hGauge := S4FundamentalConnectionCoordinates.fundamental_gamma_smooth E A hA b
    have hcm : ContMDiffOn 𝓘(ℝ, Z) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (Γg i) Ω :=
      hGauge.comp (hTangentSmooth i) hm
    exact hcm.contDiffOn
  have hSpinSmooth (i : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => S4GrassmannConnection.connectionForm (N z) (tN i z)) Ω := by
    refine (spin_form_smooth (fun z => (N z : E5)) (dN i) hNSmooth (hDNSmooth i)).congr ?_
    intro z hz
    have hCol : S4OutwardNativeOrientation.ambientColumn (N z) (tN i z) = dN i z := by
      change S4OutwardNativeOrientation.ambientColumn (N z)
        (S4NativeProjectedConnection.tangentProjection (N z) (dN i z)) = _
      rw [S4NativeProjectedConnection.projection_values.1, hPerp i z hz, zero_smul, sub_zero]
    simp only [S4GrassmannConnection.connectionForm, S4NativeClifford.nativeClifford, hCol]
  have hΛSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (Λ i) Ω :=
    kron_form_smooth (fun z => S4GrassmannConnection.connectionForm (N z) (tN i z))
      (Γg i) (hSpinSmooth i) (hΓSmooth i)
  run_tac do liftM (logBoundary "NORMAL_AMBIENT_TANGENT_AND_FORMS")
  refine ⟨hNSmooth, hSlice, hΓSmooth, hΛSmooth, ?_⟩
  obtain ⟨J₀, hJ₀, hJ₀Val, hJ₀Equation⟩ :=
    S4SameHeatFrameSplitsIntoAmbientSpinAndFundamentalConnection.the_original_two_chiral_heat_frames_have_the_same_ambient_connection
      E A hA hLeib a b c
  run_tac do liftM (logBoundary "EXACT_B721_STEREOGRAPHIC_FRAME")
  let J : Z → F₈ →L[ℂ] H := J₀ ∘ F
  let Jinv : Z → H →L[ℂ] F₈ := fun z => (J z).inverse
  have hJSmooth : ContDiffOn ℝ ∞ J Ω :=
    hJ₀.comp hF (fun z hz => (hImage z hz).1)
  have hPoint (x : E4) (hx : x ∈ O) :
      ∃ Jy : F₈ ≃L[ℂ] H, Jy.toContinuousLinearMap = J₀ x ∧
        ∀ (S : M) (K₀ : K) (v : V),
          rT (TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin K₀) v) =
            Matrix.toEuclideanLin (Matrix.kronecker S K₀) (rT v) := by
    have hpP : p x ∈ S4LocalTwistedCharts.plusBase E a b := hx.1
    have hpM : p x ∈ S4LocalTwistedCharts.minusBase E a b := hx.2
    obtain ⟨Jy, hVal, hKron, _, _⟩ :=
      S4SameUnitaryHeatColumnsInAmbientTensorBasis.the_same_chiral_heat_columns_use_the_original_ambient_tensor_matrix
        E a b (p x) hpP hpM
    refine ⟨Jy.toContinuousLinearEquiv, ?_, hKron⟩
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨v₁, v₂, rfl⟩ := pair_coordinates Xi v
    exact (hVal v₁ v₂).trans (hJ₀Val x hx v₁ v₂).symm
  run_tac do liftM (logBoundary "EXACT_B719_POINTWISE_FRAME")
  have hEquiv (z : Z) (hz : z ∈ Ω) :
      ∃ Jy : F₈ ≃L[ℂ] H, Jy.toContinuousLinearMap = J z ∧
        Jy.symm.toContinuousLinearMap = Jinv z := by
    obtain ⟨Jy, hJy, _⟩ := hPoint (F z) (hImage z hz).1
    have hVal : Jy.toContinuousLinearMap = J z := hJy
    refine ⟨Jy, hVal, ?_⟩
    change Jy.symm.toContinuousLinearMap = ContinuousLinearMap.inverse (J z)
    rw [← hVal, ContinuousLinearMap.inverse_equiv]
  have hInvSmooth : ContDiffOn ℝ ∞ Jinv Ω := by
    intro z hz
    obtain ⟨Jy, hJy, _⟩ := hEquiv z hz
    have hi : ContDiffAt ℝ ∞
        (ContinuousLinearMap.inverse : (F₈ →L[ℂ] H) → (H →L[ℂ] F₈)) (J z) := by
      rw [← hJy]
      exact (contDiffAt_map_inverse (n := ∞) Jy).restrict_scalars ℝ
    exact hi.comp_contDiffWithinAt z (hJSmooth z hz)
  run_tac do liftM (logBoundary "REAL_INVERSE_OF_SAME_COMPLEX_MAP")
  refine ⟨J, Jinv, hJSmooth, hInvSmooth, ?_, ?_, hEquiv, ?_, ?_⟩
  · intro z hz v
    obtain ⟨Jy, hJy, hInv⟩ := hEquiv z hz
    calc
      _ = Jy.symm (J z v) := congrArg (fun L : H →L[ℂ] F₈ => L (J z v)) hInv.symm
      _ = Jy.symm (Jy v) := congrArg (fun L : F₈ →L[ℂ] H => Jy.symm (L v)) hJy.symm
      _ = v := Jy.symm_apply_apply v
  · intro z hz v
    obtain ⟨Jy, hJy, hInv⟩ := hEquiv z hz
    calc
      _ = Jy (Jinv z v) := congrArg (fun L : F₈ →L[ℂ] H => L (Jinv z v)) hJy.symm
      _ = Jy (Jy.symm v) := congrArg (fun L : H →L[ℂ] F₈ => Jy (L v)) hInv.symm
      _ = v := Jy.apply_symm_apply v
  · run_tac do liftM (logBoundary "EXACT_TWO_POINTWISE_INVERSE_IDENTITIES")
    intro z hz v w
    let frameAt (q : Sphere4) : H :=
      rT (eP q (∑ j : B, v j • cp j q) + eM q (∑ j : B, w j • cm j q))
    have he : J z (Xi (WithLp.toLp 2 (v,w))) = frameAt (p (F z)) :=
      hJ₀Val (F z) (hImage z hz).1 v w
    exact he.trans (congrArg frameAt (hImage z hz).2)
  run_tac do liftM (logBoundary "EXACT_FRAME_VALUE_AFTER_NORMAL_PULLBACK")
  intro z hz i v
  obtain ⟨v₁, v₂, rfl⟩ := pair_coordinates Xi v
  let x := F z
  let d := dF i z
  let input := Xi (WithLp.toLp 2 (v₁,v₂))
  have hx : x ∈ O := (hImage z hz).1
  have hJAt : DifferentiableAt ℝ J₀ x :=
    ((hJ₀ x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hFAt : DifferentiableAt ℝ F z :=
    ((hF z hz).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hJDer : fderiv ℝ J z (b₀ i, (0 : E4)) = fderiv ℝ J₀ x d := by
    exact congrArg (fun L : Z →L[ℝ] (F₈ →L[ℂ] H) => L (b₀ i, (0 : E4)))
      (fderiv_comp z hJAt hFAt)
  run_tac do liftM (logBoundary "EXACT_NORMAL_FRAME_DERIVATIVE_CHAIN")
  let T : TangentSpace (𝓡 4) (p x) := nativeTangent c x d
  let S : M := S4GrassmannConnection.connectionForm (p x) T
  let K₀ : K := S4FundamentalConnectionCoordinates.fundamentalGamma E A b (p x) T
  run_tac do liftM (logBoundary "FIXED_STEREOGRAPHIC_GAUGE_AND_SPIN_FORMS")
  have hForm := same_tangent_matrix_form E A b (hTangent i z hz)
  run_tac do liftM (logBoundary "ACTUAL_EQUAL_TANGENTS_GIVE_SAME_FORM")
  have hLambda : Λ i z = Matrix.kronecker S (1 : K) + Matrix.kronecker (1 : M) K₀ := by
    run_tac do
      Lean.Elab.Tactic.closeMainGoalUsing `exactNormalMatrixForm fun expected _ => do
        let proof := Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName `hForm).fvarId
        let actual ← Lean.Meta.inferType proof
        let start ← liftM IO.getNumHeartbeats
        let compatible ← withTheReader Lean.Core.Context
          (fun ctx => { ctx with initHeartbeats := start, maxHeartbeats := 100000000 })
          (Lean.Meta.withReducible (Lean.Meta.isDefEq actual expected))
        unless compatible do
          throwError "The normal form expression differs from the same tangent form"
        pure proof
  run_tac do liftM (logBoundary "LITERAL_NORMAL_TENSOR_MATRIX_FORM")
  have hKron : ∀ (S : M) (K₁ : K) (v : V),
      rT (TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin K₁) v) =
        Matrix.toEuclideanLin (Matrix.kronecker S K₁) (rT v) :=
    (hPoint x hx).choose_spec.2
  run_tac do liftM (logBoundary "NORMAL_AND_STEREOGRAPHIC_DIFFERENTIAL_VALUES")
  let LP (j : B) : E4 →ₗ[ℝ] C :=
    ((readColumns (fun k => cp k (p x))).restrictScalars ℝ).comp
      (((DP (cp j) (p x)).toLinearMap).comp (nativeDirection c x))
  let LM (j : B) : E4 →ₗ[ℝ] C :=
    ((readColumns (fun k => cm k (p x))).restrictScalars ℝ).comp
      (((DM (cm j) (p x)).toLinearMap).comp (nativeDirection c x))
  have hLP (j : B) :
      rdP (p x) (DP (cp j) (p x) T) = ∑ k : Fin 4, d k • γP k j x :=
    basis_apply (LP j) d
  have hLM (j : B) :
      rdM (p x) (DM (cm j) (p x) T) = ∑ k : Fin 4, d k • γM k j x :=
    basis_apply (LM j) d
  have hPSum :
      (∑ j : B, v₁ j • rdP (p x) (DP (cp j) (p x) T)) =
        ∑ k : Fin 4, d k • (∑ j : B, v₁ j • γP k j x) := by
    simp_rw [hLP]
    exact mixed_sum d v₁ (fun k j => γP k j x)
  have hMSum :
      (∑ j : B, v₂ j • rdM (p x) (DM (cm j) (p x) T)) =
        ∑ k : Fin 4, d k • (∑ j : B, v₂ j • γM k j x) := by
    simp_rw [hLM]
    exact mixed_sum d v₂ (fun k j => γM k j x)
  have hGamma :
      Xi (WithLp.toLp 2
        (∑ j : B, v₁ j • rdP (p x) (DP (cp j) (p x) T),
         ∑ j : B, v₂ j • rdM (p x) (DM (cm j) (p x) T))) = Γ i z input := by
    rw [hPSum, hMSum]
    exact (hΓ i z hz (WithLp.toLp 2 (v₁,v₂))).symm
  run_tac do liftM (logBoundary "ORIGINAL_GAMMA_FIRST_DIRECTION_COLUMNS")
  have hStereographic := hJ₀Equation x hx d v₁ v₂
  run_tac do liftM (logBoundary "ORIGINAL_STEREOGRAPHIC_FRAME_EQUATION_APPLIED")
  have hLocal : (fderiv ℝ J₀ x d) input +
    (rT.toLinearMap.comp
      (((TensorProduct.map (Matrix.toEuclideanLin S) LinearMap.id) +
        TensorProduct.map LinearMap.id (S4NativeSpinBundles.matrixActionComplex K₀).toLinearMap).comp
          rT.symm.toLinearMap)) (J₀ x input) =
    J₀ x (Xi (WithLp.toLp 2
      (∑ j : B, v₁ j • rdP (p x) (DP (cp j) (p x) T),
       ∑ j : B, v₂ j • rdM (p x) (DM (cm j) (p x) T)))) := by
    run_tac do
      Lean.Elab.Tactic.closeMainGoalUsing `exactStereographicFrameEquation fun expected _ => do
        let proof := Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName `hStereographic).fvarId
        let actual ← Lean.Meta.inferType proof
        let start ← liftM IO.getNumHeartbeats
        let compatible ← withTheReader Lean.Core.Context
          (fun ctx => { ctx with initHeartbeats := start, maxHeartbeats := 100000000 })
          (Lean.Meta.withReducible (Lean.Meta.isDefEq actual expected))
        unless compatible do
          let lhsRhs (e : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do
            return (← Lean.Meta.withReducible (Lean.Meta.whnf e)).getAppArgs
          let source ← lhsRhs actual
          let target ← lhsRhs expected
          if source.size == 3 && target.size == 3 then
            let left ← Lean.Meta.withReducible (Lean.Meta.isDefEq source[1]! target[1]!)
            let right ← Lean.Meta.withReducible (Lean.Meta.isDefEq source[2]! target[2]!)
            Lean.withOptions (fun opts => opts.set `pp.maxDepth (7 : Nat)) do
              unless left do
                Lean.logInfo m!"left actual: {source[1]!}; left target: {target[1]!}"
              unless right do
                Lean.logInfo m!"right actual: {source[2]!}; right target: {target[2]!}"
          throwError "The normalized expression differs from the actual B721 frame equation"
        pure proof
  run_tac do liftM (logBoundary "EXACT_B721_FRAME_EQUATION_IN_ORIGINAL_NORMAL_DATA")
  have hJVal : J₀ x = J z := rfl
  simp only [LinearMap.comp_apply, hJVal] at hLocal
  rw [tensor_connection_action rT hKron S K₀ (J z input), hGamma] at hLocal
  run_tac do liftM (logBoundary "EXACT_TENSOR_ACTION_AND_NORMAL_GAMMA")
  rw [hJDer, hLambda]
  exact hLocal

run_cmd logBoundary "SAME_B721_FRAME_INVERSE_AND_NORMAL_CONNECTION_IDENTITY"
run_cmd logBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNormalHeatFrameAndItsActualConnection
