import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicCovariantDerivatives
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameUnitaryCovariantDerivativesInNormalCoordinates

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev S4 := S4StereographicMetric.S4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B709:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f50037843043_B709_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem basis_expansion (v : E4) : ∑ k : Fin 4, v k • basis k = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem map_basis_expansion {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (L : E4 →ₗ[ℝ] G) (v : E4) :
    L v = ∑ k : Fin 4, v k • L (basis k) := calc
  L v = L (∑ k : Fin 4, v k • basis k) := congrArg L (basis_expansion v).symm
  _ = _ := by simp only [map_sum, map_smul]

private theorem native_column_is_derivative (c : Bool) (F : E4 → E4) (x v : E4)
    (hF : ContDiffAt ℝ ∞ F x) :
    mfderiv 𝓘(ℝ,E4) (𝓡 4) (fun y : E4 => sphereMap c (F y)) x v =
      nativeTangent c (F x) (fderiv ℝ F x v) := by
  have hSphere := (sphereMap_smooth c ∞).mdifferentiableAt (by simp) (x := F x)
  have hFManifold := hF.contMDiffAt.mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ,E4) (𝓡 4) (sphereMap c ∘ F) x v = _
  rw [mfderiv_comp x hSphere hFManifold, mfderiv_eq_fderiv]
  rfl

run_cmd recordBoundary "NATIVE_COLUMNS_FROM_MFDERIV_END"

/-- The same coefficient read, regarded as real-linear for the tangent expansion. -/
private def coordinatesLinear {V : S4 → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [∀ p, InnerProductSpace ℂ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
    (column : Column → (p : S4) → V p) (p : S4) : V p →ₗ[ℝ] Coordinates :=
  ((WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi (fun j : Column => (innerSL ℂ (column j p)).toLinearMap))).restrictScalars ℝ

set_option linter.style.haveILetI false in
theorem the_same_plus_covariant_derivatives_pull_back_to_the_normal_columns :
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
(∀ (f : S4StereographicMetric.S4 → ℂ) (t : (q : S4StereographicMetric.S4) → E.Fiber q),
  ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
  ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
    A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
(∀ (s t : (q : S4StereographicMetric.S4) → E.Fiber q),
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
  ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
    mvfderiv (𝓡 4) (fun x : S4StereographicMetric.S4 => inner ℂ (s x) (t x)) q v =
      inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
∀ (a b : S4StereographicMetric.S4) (c : Bool),
let V := TwistedPlus E;
let U := S4LocalTwistedCharts.plusBase E a b;
let O := sphereMap c ⁻¹' U;
let e := S4LocalTwistedCharts.plusChart a;
let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let B := Fin 2 × Fin 2;
let C := EuclideanSpace ℂ B;
let column := fun (j : B) (p : S4StereographicMetric.S4) =>
  (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
let coord := fun (p : S4StereographicMetric.S4) (z : V p) =>
  (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
let coeff := fun (i : Fin 4) (j : B) (x : E4) =>
  coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x));
∀ (Ω : Set E4), IsOpen Ω → ∀ (F : E4 → E4),
  Set.MapsTo F Ω O → ContDiffOn ℝ ∞ F Ω →
  let N := fun x : E4 => sphereMap c (F x);
  let h := fun (i : Fin 4) (x : E4) => fderiv ℝ F x (basis i);
  let col := fun (i : Fin 4) (x : E4) => nativeTangent c (F x) (h i x);
  let cov := fun (i : Fin 4) (f : E4 → C) (x : E4) =>
    fderiv ℝ f x (basis i) + ∑ k : Fin 4,
      h i x k • (∑ j : B, f x j • coeff k j (F x));
  (∀ x ∈ Ω, ∀ i, mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (basis i) = col i x) ∧
  ∀ (σ : (p : S4StereographicMetric.S4) → V p),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
    let f := fun x => coord (N x) (σ (N x));
    ContDiffOn ℝ ∞ f Ω ∧
    (∀ x ∈ Ω, ∀ i, coord (N x) (D σ (N x) (col i x)) = cov i f x) ∧
    ∀ W : Fin 4 → S4NativeProjectedConnection.NativeVectorField,
      (∀ j, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' E4 q (W j q))) →
      (∀ x ∈ Ω, ∀ j, W j (N x) = col j x) →
      let η := fun (j : Fin 4) (q : S4StereographicMetric.S4) => D σ q (W j q);
      ∀ x ∈ Ω, ∀ i j, coord (N x) (D (η j) (N x) (col i x)) = cov i (cov j f) x := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeibniz hMetric a b c V U O e D B C column coord Y coeff
  have hChart :=
    (S4TwistedStereographicCovariantDerivatives.twistedPlus_stereographic_covariant_derivative
      E A hA hLeibniz hMetric a b c).2.2
  intro Ω hΩ F hMaps hSmooth N h col cov
  have hO : IsOpen (sphereMap c ⁻¹' U) := (S4LocalTwistedCharts.plus_base_open E a b).preimage (sphereMap_smooth c ∞).continuous
  have hFAt (x : E4) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ F x :=
    hSmooth.contDiffAt (hΩ.mem_nhds hx)
  have first (σ : (p : S4) → V p)
      (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
        (fun p => Bundle.TotalSpace.mk' TensorModel p (σ p))) :
      let f := fun x => coord (N x) (σ (N x));
      ContDiffOn ℝ ∞ f Ω ∧
      ∀ x ∈ Ω, ∀ i, coord (N x) (D σ (N x) (col i x)) = cov i f x := by
    intro f
    let g := fun y : E4 => coord (sphereMap c y) (σ (sphereMap c y))
    obtain ⟨hG, hLaw⟩ := hChart σ hσ.contMDiffOn
    refine ⟨hG.comp hSmooth hMaps, ?_⟩
    intro x hx i
    have hgAt : DifferentiableAt ℝ g (F x) :=
      (hG.contDiffAt (hO.mem_nhds (hMaps hx))).differentiableAt (by simp)
    have hChain : fderiv ℝ f x (basis i) = fderiv ℝ g (F x) (h i x) := by
      change fderiv ℝ (g ∘ F) x (basis i) = _
      rw [fderiv_comp x hgAt ((hFAt x hx).differentiableAt (by simp))]
      rfl
    let L : E4 →ₗ[ℝ] C :=
      (coordinatesLinear (V := V) column (N x)).comp ((D σ (N x)).toLinearMap.comp
        (mfderiv 𝓘(ℝ,E4) (𝓡 4) (sphereMap c) (F x)).toLinearMap)
    have hBasis (k : Fin 4) :
        L (basis k) = fderiv ℝ g (F x) (basis k) + ∑ j : Column, f x j • coeff k j (F x) :=
      hLaw k (F x) (hMaps hx)
    change L (h i x) =
      fderiv ℝ f x (basis i) + ∑ k : Fin 4, h i x k • (∑ j : Column, f x j • coeff k j (F x))
    rw [map_basis_expansion L (h i x)]
    simp only [hBasis, smul_add, Finset.sum_add_distrib]
    rw [hChain]
    congr 1
    exact (map_basis_expansion (fderiv ℝ g (F x)).toLinearMap (h i x)).symm
  refine ⟨fun x hx i => native_column_is_derivative c F x (basis i) (hFAt x hx), ?_⟩
  intro σ hσ f
  obtain ⟨hf, hFirst⟩ := first σ hσ
  refine ⟨hf, hFirst, ?_⟩
  intro W hW hWValue η x hx i j
  let g := fun y => coord (N y) (η j (N y))
  have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (∞ + 1)
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    exact hσ.contMDiffOn
  have hDσ :=
    S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1 E A hA hLeibniz σ hσOn
  have hEta : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (η j q)) :=
    (contMDiffOn_univ.mp hDσ).clm_bundle_apply (hW j)
  have hGerm : Set.EqOn g (cov j f) Ω := by
    intro y hy
    change coord (N y) (D σ (N y) (W j (N y))) = cov j f y
    rw [hWValue y hy j]
    exact hFirst y hy j
  have hEventually : g =ᶠ[𝓝 x] cov j f :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun _ hy => hGerm hy)
  have hBoth := (first (η j) hEta).2 x hx i
  change coord (N x) (D (η j) (N x) (col i x)) = cov i g x at hBoth
  rw [hBoth]
  change fderiv ℝ g x (basis i) + (∑ k : Fin 4, h i x k • ∑ l : Column, g x l • coeff k l (F x)) =
    fderiv ℝ (cov j f) x (basis i) +
      (∑ k : Fin 4, h i x k • ∑ l : Column, cov j f x l • coeff k l (F x))
  rw [hEventually.fderiv_eq, hGerm hx]

run_cmd recordBoundary "ACTUAL_PLUS_PULLBACK_END"


set_option linter.style.haveILetI false in
theorem the_same_minus_covariant_derivatives_pull_back_to_the_normal_columns :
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
(∀ (f : S4StereographicMetric.S4 → ℂ) (t : (q : S4StereographicMetric.S4) → E.Fiber q),
  ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
  ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
    A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
(∀ (s t : (q : S4StereographicMetric.S4) → E.Fiber q),
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
  ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
    mvfderiv (𝓡 4) (fun x : S4StereographicMetric.S4 => inner ℂ (s x) (t x)) q v =
      inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
∀ (a b : S4StereographicMetric.S4) (c : Bool),
let V := TwistedMinus E;
let U := S4LocalTwistedCharts.minusBase E a b;
let O := sphereMap c ⁻¹' U;
let e := S4LocalTwistedCharts.minusChart a;
let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let B := Fin 2 × Fin 2;
let C := EuclideanSpace ℂ B;
let column := fun (j : B) (p : S4StereographicMetric.S4) =>
  (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
let coord := fun (p : S4StereographicMetric.S4) (z : V p) =>
  (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
let coeff := fun (i : Fin 4) (j : B) (x : E4) =>
  coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x));
∀ (Ω : Set E4), IsOpen Ω → ∀ (F : E4 → E4),
  Set.MapsTo F Ω O → ContDiffOn ℝ ∞ F Ω →
  let N := fun x : E4 => sphereMap c (F x);
  let h := fun (i : Fin 4) (x : E4) => fderiv ℝ F x (basis i);
  let col := fun (i : Fin 4) (x : E4) => nativeTangent c (F x) (h i x);
  let cov := fun (i : Fin 4) (f : E4 → C) (x : E4) =>
    fderiv ℝ f x (basis i) + ∑ k : Fin 4,
      h i x k • (∑ j : B, f x j • coeff k j (F x));
  (∀ x ∈ Ω, ∀ i, mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (basis i) = col i x) ∧
  ∀ (σ : (p : S4StereographicMetric.S4) → V p),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
    let f := fun x => coord (N x) (σ (N x));
    ContDiffOn ℝ ∞ f Ω ∧
    (∀ x ∈ Ω, ∀ i, coord (N x) (D σ (N x) (col i x)) = cov i f x) ∧
    ∀ W : Fin 4 → S4NativeProjectedConnection.NativeVectorField,
      (∀ j, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' E4 q (W j q))) →
      (∀ x ∈ Ω, ∀ j, W j (N x) = col j x) →
      let η := fun (j : Fin 4) (q : S4StereographicMetric.S4) => D σ q (W j q);
      ∀ x ∈ Ω, ∀ i j, coord (N x) (D (η j) (N x) (col i x)) = cov i (cov j f) x := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeibniz hMetric a b c V U O e D B C column coord Y coeff
  have hChart :=
    (S4TwistedStereographicCovariantDerivatives.twistedMinus_stereographic_covariant_derivative
      E A hA hLeibniz hMetric a b c).2.2
  intro Ω hΩ F hMaps hSmooth N h col cov
  have hO : IsOpen (sphereMap c ⁻¹' U) := (S4LocalTwistedCharts.minus_base_open E a b).preimage (sphereMap_smooth c ∞).continuous
  have hFAt (x : E4) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ F x :=
    hSmooth.contDiffAt (hΩ.mem_nhds hx)
  have first (σ : (p : S4) → V p)
      (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
        (fun p => Bundle.TotalSpace.mk' TensorModel p (σ p))) :
      let f := fun x => coord (N x) (σ (N x));
      ContDiffOn ℝ ∞ f Ω ∧
      ∀ x ∈ Ω, ∀ i, coord (N x) (D σ (N x) (col i x)) = cov i f x := by
    intro f
    let g := fun y : E4 => coord (sphereMap c y) (σ (sphereMap c y))
    obtain ⟨hG, hLaw⟩ := hChart σ hσ.contMDiffOn
    refine ⟨hG.comp hSmooth hMaps, ?_⟩
    intro x hx i
    have hgAt : DifferentiableAt ℝ g (F x) :=
      (hG.contDiffAt (hO.mem_nhds (hMaps hx))).differentiableAt (by simp)
    have hChain : fderiv ℝ f x (basis i) = fderiv ℝ g (F x) (h i x) := by
      change fderiv ℝ (g ∘ F) x (basis i) = _
      rw [fderiv_comp x hgAt ((hFAt x hx).differentiableAt (by simp))]
      rfl
    let L : E4 →ₗ[ℝ] C :=
      (coordinatesLinear (V := V) column (N x)).comp ((D σ (N x)).toLinearMap.comp
        (mfderiv 𝓘(ℝ,E4) (𝓡 4) (sphereMap c) (F x)).toLinearMap)
    have hBasis (k : Fin 4) :
        L (basis k) = fderiv ℝ g (F x) (basis k) + ∑ j : Column, f x j • coeff k j (F x) :=
      hLaw k (F x) (hMaps hx)
    change L (h i x) =
      fderiv ℝ f x (basis i) + ∑ k : Fin 4, h i x k • (∑ j : Column, f x j • coeff k j (F x))
    rw [map_basis_expansion L (h i x)]
    simp only [hBasis, smul_add, Finset.sum_add_distrib]
    rw [hChain]
    congr 1
    exact (map_basis_expansion (fderiv ℝ g (F x)).toLinearMap (h i x)).symm
  refine ⟨fun x hx i => native_column_is_derivative c F x (basis i) (hFAt x hx), ?_⟩
  intro σ hσ f
  obtain ⟨hf, hFirst⟩ := first σ hσ
  refine ⟨hf, hFirst, ?_⟩
  intro W hW hWValue η x hx i j
  let g := fun y => coord (N y) (η j (N y))
  have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (∞ + 1)
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    exact hσ.contMDiffOn
  have hDσ :=
    S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.2 E A hA hLeibniz σ hσOn
  have hEta : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun q => Bundle.TotalSpace.mk' TensorModel q (η j q)) :=
    (contMDiffOn_univ.mp hDσ).clm_bundle_apply (hW j)
  have hGerm : Set.EqOn g (cov j f) Ω := by
    intro y hy
    change coord (N y) (D σ (N y) (W j (N y))) = cov j f y
    rw [hWValue y hy j]
    exact hFirst y hy j
  have hEventually : g =ᶠ[𝓝 x] cov j f :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun _ hy => hGerm hy)
  have hBoth := (first (η j) hEta).2 x hx i
  change coord (N x) (D (η j) (N x) (col i x)) = cov i g x at hBoth
  rw [hBoth]
  change fderiv ℝ g x (basis i) + (∑ k : Fin 4, h i x k • ∑ l : Column, g x l • coeff k l (F x)) =
    fderiv ℝ (cov j f) x (basis i) +
      (∑ k : Fin 4, h i x k • ∑ l : Column, cov j f x l • coeff k l (F x))
  rw [hEventually.fderiv_eq, hGerm hx]

run_cmd recordBoundary "ACTUAL_MINUS_PULLBACK_END"


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameUnitaryCovariantDerivativesInNormalCoordinates
