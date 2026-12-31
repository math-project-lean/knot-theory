import KnotHolonomy.ProofExecution20261113.S4SameNormalPotentialInItsActualMovingMatrixFrame
import KnotHolonomy.ProofExecution20261113.S4SameNativeRadialHeatTransportSplitsIntoActualSpinGauge
import KnotHolonomy.ProofExecution20261113.S4SameRadialOperatorInItsActualCenterBasis
import KnotHolonomy.ProofExecution20261113.S4ActualRadialSpinFiltrationKillsLinearIdentityHeatJets
import KnotHolonomy.ProofExecution20261113.S4SameNormalCenterIdentityHeatTrace

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNormalLinearHeatJetTracesVanish

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B760:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dee69c0e83f0_B760_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem first_slot_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E4 × E4 → V) (x y : E4) (hf : DifferentiableAt ℝ f (x,y)) (v : E4) :
    fderiv ℝ (fun t : E4 => f (t,y)) x v = fderiv ℝ f (x,y) (v, (0 : E4)) := by
  have hIn : HasFDerivAt (fun t : E4 => (t,y))
      ((ContinuousLinearMap.id ℝ E4).prod (0 : E4 →L[ℝ] E4)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp x hIn).fderiv v

private theorem first_slot_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O Y : Set E4} {f : E4 × E4 → V} (hf : ContDiffOn ℝ ∞ f (O ×ˢ Y))
    {y : E4} (hy : y ∈ Y) : ContDiffOn ℝ ∞ (fun x => f (x,y)) O :=
  hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => ⟨hx,hy⟩)

private theorem direction_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set (E4 × E4)} (hS : IsOpen S) {f : E4 × E4 → V}
    (hf : ContDiffOn ℝ ∞ f S) (v : E4 × E4) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) S :=
  (hf.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const

private theorem first_slot_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O Y : Set E4} (hO : IsOpen O) (hY : IsOpen Y)
    {f : E4 × E4 → V} {g : E4 → V} {y : E4} (hy : y ∈ Y)
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ Y)) (he : EqOn g (fun x => f (x,y)) O)
    {x : E4} (hx : x ∈ O) (v : E4) :
    fderiv ℝ g x v = fderiv ℝ f (x,y) (v, (0 : E4)) := by
  have hfg : g =ᶠ[𝓝 x] fun t => f (t,y) :=
    Filter.mem_of_superset (hO.mem_nhds hx) (fun _ hz => he hz)
  rw [hfg.fderiv_eq (𝕜 := ℝ)]
  exact first_slot_derivative f x y
    ((hf.differentiableOn (by simp) _ ⟨hx,hy⟩).differentiableAt ((hO.prod hY).mem_nhds ⟨hx,hy⟩)) v

private theorem second_first_slot_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O Y : Set E4} (hO : IsOpen O) (hY : IsOpen Y)
    {f : E4 × E4 → V} {g : E4 → V} {y : E4} (hy : y ∈ Y)
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ Y)) (he : EqOn g (fun x => f (x,y)) O)
    {x : E4} (hx : x ∈ O) (v : E4) :
    fderiv ℝ (fun t => fderiv ℝ g t v) x v =
      fderiv ℝ (fun z => fderiv ℝ f z (v, (0 : E4))) (x,y) (v, (0 : E4)) :=
  first_slot_congr hO hY hy (direction_smooth (hO.prod hY) hf (v,0))
    (fun _ ht => first_slot_congr hO hY hy hf he ht v) hx v

private theorem sphere_derivative_tangent {f : E4 → S4StereographicMetric.S4} {x : E4}
    (hf : DifferentiableAt ℝ (fun t => (f t : E5)) x) (v : E4) :
    inner ℝ (f x : E5) (fderiv ℝ (fun t => (f t : E5)) x v) = 0 := by
  have hc : (fun t => ‖(f t : E5)‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext t
    rw [mem_sphere_zero_iff_norm.mp (f t).property, one_pow]
  have hn := DFunLike.congr_fun hf.hasFDerivAt.norm_sq.fderiv v
  have hconst : fderiv ℝ (fun _ : E4 => (1 : ℝ)) x = 0 :=
    (hasFDerivAt_const (1 : ℝ) x).fderiv
  rw [hc, hconst] at hn
  have hh : (2 : ℕ) • inner ℝ (f x : E5) (fderiv ℝ (fun t => (f t : E5)) x v) = 0 := by
    simpa only [zero_apply, ContinuousLinearMap.comp_apply, smul_apply,
      innerSL_apply_apply] using hn.symm
  rw [two_nsmul] at hh
  linarith

run_cmd recordBoundary "FIRST_SLOT_DERIVATIVES_CHECKED"

private theorem smooth_complex_comp {X A B C : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedSpace ℝ C] [IsScalarTower ℝ ℂ C]
    {S : Set X} {f : X → A →L[ℂ] B} {g : X → B →L[ℂ] C}
    (hg : ContDiffOn ℝ ∞ g S) (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun x => (g x).comp (f x)) S := by
  have h : IsBoundedBilinearMap ℝ (fun p : (B →L[ℂ] C) × (A →L[ℂ] B) => p.1.comp p.2) := {
    add_left x₁ x₂ y := by ext v; simp
    add_right x y₁ y₂ := by ext v; simp
    smul_left r x y := by ext v; simp
    smul_right r x y := by
      ext v
      change x (r • y v) = r • x (y v)
      exact (x.restrictScalars ℝ).map_smul r (y v)
    bound := ⟨1, by norm_num, fun x y => by simpa only [one_mul] using x.opNorm_comp_le y⟩ }
  exact h.contDiff.comp₂_contDiffOn hg hf

private abbrev TensorIndex := (Fin 2 ⊕ Fin 2) × Fin 2
private abbrev NativeSpace := EuclideanSpace ℂ TensorIndex
private abbrev NativeMatrix := Matrix TensorIndex TensorIndex ℂ
private abbrev NativeEnd := NativeSpace →L[ℂ] NativeSpace

set_option linter.style.haveILetI false in
private theorem smooth_native_matrix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {f : X → NativeEnd} {m : X → NativeMatrix}
    (hf : ContDiffOn ℝ ∞ f S)
    (hm : ∀ x ∈ S, ∀ v : NativeSpace, f x v = Matrix.toEuclideanLin (m x) v) :
    ContDiffOn ℝ ∞ m S := by
  let e : NativeMatrix ≃ₗ[ℂ] NativeEnd :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ NativeEnd :=
    FiniteDimensional.of_injective (e.symm.toLinearMap.restrictScalars ℝ) e.symm.injective
  let read := (e.symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  refine (read.contDiff.comp_contDiffOn hf).congr ?_
  intro x hx
  have he : f x = e (m x) := ContinuousLinearMap.ext (hm x hx)
  change m x = e.symm (f x)
  rw [he, e.symm_apply_apply]

run_cmd recordBoundary "READ_OF_SMOOTH_NATIVE_MATRIX_CHECKED"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_normal_radial_linear_heat_jets_have_zero_actual_supertrace :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (a b : S4StereographicMetric.S4) (c : Bool) (N : E4 × E4 → S4StereographicMetric.S4),
  (∀ z : E4 × E4, (N z : E5) =
    Real.cos ‖z.1‖ • ((S4StereographicMetric.sphereMap c z.2 : S4StereographicMetric.S4) : E5) +
      Real.sinc ‖z.1‖ • ((S4StereographicMetric.conformalFactor z.2)⁻¹ •
        S4StereographicMetric.ambientDerivative c z.2 z.1)) →
let B := Fin 2 × Fin 2;
let I := (Fin 2 ⊕ Fin 2) × Fin 2;
let C := EuclideanSpace ℂ B;
let Pair := WithLp 2 (C × C);
let F₈ := EuclideanSpace ℂ (Fin 8);
let H := EuclideanSpace ℂ I;
let W := Matrix I I ℂ;
let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
  (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)));
let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx);
let e := S4LocalTwistedCharts.fundamentalChart E b;
let V := H4 ⊗[ℂ] ASDSectors.SU2Model;
let tBasis : Basis I ℂ V := (EuclideanSpace.basisFun (Fin 2 ⊕ Fin 2) ℂ).toBasis.tensorProduct
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis;
let hBasis := (EuclideanSpace.basisFun I ℂ).toBasis;
let rT : V ≃ₗ[ℂ] H := tBasis.equiv hBasis (Equiv.refl I);
let eP := fun p : S4StereographicMetric.S4 =>
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype
    (e.continuousLinearMapAt ℂ p).toLinearMap;
let eM := fun p : S4StereographicMetric.S4 =>
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype
    (e.continuousLinearMapAt ℂ p).toLinearMap;
let cp := fun (p : S4StereographicMetric.S4) (j : B) =>
  ((S4LocalTwistedCharts.plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
let cm := fun (p : S4StereographicMetric.S4) (j : B) =>
  ((S4LocalTwistedCharts.minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
let unP := fun (p : S4StereographicMetric.S4) (z : C) => ∑ j : B, z j • cp p j;
let unM := fun (p : S4StereographicMetric.S4) (z : C) => ∑ j : B, z j • cm p j;
∀ (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (r : ℝ) (Y : Set E4),
  0 < r → r < Real.pi / 2 → IsOpen Y →
let Z := E4 × E4;
let M₈ := F₈ →L[ℂ] F₈;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let M := S4AmbientClifford.M;
let Ω := Metric.ball (0 : E4) r ×ˢ Y;
  ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) Ω →
  (∀ z ∈ Ω, N z ∈ S4LocalTwistedCharts.plusBase E a b ∧
    N z ∈ S4LocalTwistedCharts.minusBase E a b) →
let bN := S4StereographicMetric.basis;
let nD := fun (i : Fin 4) (z : Z) =>
  fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (bN i);
let metricN := fun (z : Z) (i j : Fin 4) => inner ℝ (nD i z) (nD j z);
let gramN : Z → Matrix (Fin 4) (Fin 4) ℝ := metricN;
let giN := fun (i j : Fin 4) (z : Z) =>
  (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gramN z)) i j;
let dR := fun (i : Fin 4) (f : Z → ℝ) (z : Z) =>
  fderiv ℝ f z (bN i, (0 : E4));
let lcN := fun (k i j : Fin 4) (z : Z) => (1 / 2 : ℝ) * ∑ l : Fin 4,
  giN k l z * (dR i (fun w => metricN w j l) z +
    dR j (fun w => metricN w i l) z - dR l (fun w => metricN w i j) z);
let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (nD i z);
let γG := fun (i : Fin 4) (z : Z) =>
  S4FundamentalConnectionCoordinates.fundamentalGamma E A b (N z) (tN i z);
let dG := fun (i : Fin 4) (f : Z → K) (z : Z) =>
  fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 (bN i);
let FG := fun (i j : Fin 4) (z : Z) =>
  dG i (γG j) z - dG j (γG i) z + γG i z * γG j z - γG j z * γG i z;
let Λmat := fun (i : Fin 4) (z : Z) => Matrix.kronecker
  (S4GrassmannConnection.connectionForm (N z) (tN i z)) (1 : K) +
    Matrix.kronecker (1 : M) (γG i z);
let Cmat := fun (i : Fin 4) (z : Z) => S4NativeClifford.nativeClifford (N z) (tN i z);
let pullGauge := fun (z : Z) (T : K) =>
  (e.symmL ℂ (N z)).toLinearMap.comp
    ((S4NativeSpinBundles.matrixActionComplex T).toLinearMap.comp
      (e.continuousLinearMapAt ℂ (N z)).toLinearMap);
let readP := fun (z : Z) (s : TwistedPlus E (N z)) =>
  (WithLp.toLp 2 (fun j : B => inner ℂ (cp (N z) j) s) : C);
let readMch := fun (z : Z) (s : TwistedMinus E (N z)) =>
  (WithLp.toLp 2 (fun j : B => inner ℂ (cm (N z) j) s) : C);
let curvP := fun (z : Z) (i k j l : Fin 4) (u : C) =>
  readP z (S4TwistedClifford.twistedCliffordMinus E (N z) (tN i z)
    (S4TwistedClifford.twistedCliffordPlus E (N z) (tN j z)
      (TensorProduct.map LinearMap.id (pullGauge z (FG k l z)) (unP (N z) u))));
let curvM := fun (z : Z) (i k j l : Fin 4) (u : C) =>
  readMch z (S4TwistedClifford.twistedCliffordPlus E (N z) (tN i z)
    (S4TwistedClifford.twistedCliffordMinus E (N z) (tN j z)
      (TensorProduct.map LinearMap.id (pullGauge z (FG k l z)) (unM (N z) u))));
let potMatrix := fun (z : Z) => (3 : ℂ) • (1 : W) + (1 / 2 : ℂ) •
  ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
    (giN i k z * giN j l z) • Matrix.kronecker (Cmat i z * Cmat j z) (FG k l z);
let aN := fun (z : Z) => (Real.sqrt (Real.sinc ‖z.1‖ ^ 3))⁻¹;
  (∀ i, ContDiffOn ℝ ∞ (γG i) Ω) → (∀ i, ContDiffOn ℝ ∞ (Λmat i) Ω) →
  ContDiffOn ℝ ∞ aN Ω → (∀ z ∈ Ω, aN z ≠ 0) →
  (∀ i j, ContDiffOn ℝ ∞ (giN i j) Ω) → (∀ k i j, ContDiffOn ℝ ∞ (lcN k i j) Ω) →
∀ (Γ : Fin 4 → Z → M₈) (Rpar Vpot : Z → M₈)
  (J : Z → F₈ →L[ℂ] H) (Jinv : Z → H →L[ℂ] F₈),
  (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) → ContDiffOn ℝ ∞ Rpar Ω → ContDiffOn ℝ ∞ Vpot Ω →
  ContDiffOn ℝ ∞ J Ω → ContDiffOn ℝ ∞ Jinv Ω →
  (∀ z ∈ Ω, ∀ v : F₈, Jinv z (J z v) = v) →
  (∀ z ∈ Ω, ∀ v : H, J z (Jinv z v) = v) →
  (∀ z ∈ Ω, ∃ Jy : F₈ ≃L[ℂ] H, Jy.toContinuousLinearMap = J z ∧
    Jy.symm.toContinuousLinearMap = Jinv z) →
  (∀ z ∈ Ω, ∀ v w : C, J z (Xi (WithLp.toLp 2 (v,w))) =
    rT (eP (N z) (unP (N z) v) + eM (N z) (unM (N z) w))) →
  (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧ Rpar z * (Rpar z).adjoint = (1 : M₈)) →
  (∀ y ∈ Y, Rpar (0,y) = (1 : M₈)) →
  (∀ z ∈ Ω, fderiv ℝ Rpar z (z.1, (0 : E4)) =
    -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) →
  (∀ z ∈ Ω, ∀ (i : Fin 4) (v : F₈),
    (fderiv ℝ J z (bN i, (0 : E4))) v + Matrix.toEuclideanLin (Λmat i z) (J z v) = J z (Γ i z v)) →
  (∀ z ∈ Ω, ∀ u : Pair,
    let v := WithLp.ofLp u;
    Vpot z (Xi u) = Xi (WithLp.toLp 2
      ((3 : ℂ) • v.1 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (giN i k z * giN j l z) • curvP z i k j l v.1,
       (3 : ℂ) • v.2 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (giN i k z * giN j l z) • curvM z i k j l v.2))) →
let d := fun (i : Fin 4) (Q : Z → M₈) (z : Z) => fderiv ℝ Q z (bN i, (0 : E4));
let Ar := fun (i : Fin 4) (z : Z) => (Rpar z).adjoint * (d i Rpar z + Γ i z * Rpar z);
let Vr := fun (z : Z) => (Rpar z).adjoint * Vpot z * Rpar z;
let Lrad := fun z : Z => ∑ i : Fin 4, ∑ j : Fin 4, giN i j z •
  (d i (Ar j) z + ((aN z)⁻¹ * dR i aN z) • Ar j z +
    ((aN z)⁻¹ * dR j aN z) • Ar i z - ∑ k : Fin 4, lcN k i j z • Ar k z);
let dLap := fun (T : Z → M₈) (z : Z) => ∑ i : Fin 4, d i (d i T) z;
  ContDiffOn ℝ ∞ Lrad Ω →
  (∀ z ∈ Ω, ∀ v : F₈, J z (Vpot z v) = Matrix.toEuclideanLin (potMatrix z) (J z v)) ∧
  ∀ y ∈ Y, ∀ (Jy : F₈ ≃L[ℂ] H), Jy.toContinuousLinearMap = J (0,y) →
    let readMat := fun (T : M₈) => LinearMap.toMatrixAlgEquiv (hBasis.map Jy.symm.toLinearEquiv) T.toLinearMap;
    let grade := Matrix.kronecker (S4AmbientClifford.G (N (0,y) : E5)) (1 : K);
    Matrix.trace (grade * readMat (dLap Vr (0,y))) = 0 ∧
    Matrix.trace (grade * readMat (dLap Lrad (0,y))) = 0
:= by
  run_tac do liftM (recordBoundary "EXACT_PUBLIC_PROOF_ENTER")
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b c N hN B I C Pair F₈ H W idx Xi e V tBasis hBasis rT eP eM cp cm unP unM
    A r Y hr hrHalf hY Z M₈ K M Ω hNSmooth hBase bN nD metricN gramN giN dR lcN tN γG dG FG
    Λmat Cmat pullGauge readP readMch curvP curvM potMatrix aN hγ hΛ haN haNNe hGi hLc
    Γ Rpar Vpot J Jinv hΓ hRpar hVpot hJ hJinv hJLeft hJRight hJy hFrameValue
    hRUnit hRZero hROde hFrame hPotValue d Ar Vr Lrad dLap hLrad
  run_tac do liftM (recordBoundary "ORIGINAL_INPUTS_INTRODUCED")
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have hReadPot : ∀ z ∈ Ω, ∀ v : F₈,
      J z (Vpot z v) = Matrix.toEuclideanLin (potMatrix z) (J z v) := by
    intro z hz v
    obtain ⟨Jz, hJz, _⟩ := hJy z hz
    have hValue (w : F₈) : Jz w = J z w := DFunLike.congr_fun hJz w
    have originalPotential := hPotValue z hz
    run_tac do liftM (recordBoundary "ACTUAL_B754_POINTWISE_ARGUMENTS_READY")
    have h := S4SameNormalPotentialInItsActualMovingMatrixFrame.the_original_normal_potential_reads_the_actual_cartan_matrix_at_each_point
      E a b c N hN z (hBase z hz).1 (hBase z hz).2 A Jz.toLinearEquiv (Vpot z)
      (fun v w => by
        change Jz (Xi (WithLp.toLp 2 (v,w))) = _
        rw [hValue]
        exact hFrameValue z hz v w)
      (by
        run_tac do
          Lean.Elab.Tactic.closeMainGoalUsing `useOriginalPotential fun expected _ => do
            liftM (recordBoundary "ACTUAL_B754_ORIGINAL_POTENTIAL_COMPARED")
            let witness := Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName `originalPotential).fvarId
            let original ← Lean.Meta.inferType witness
            let started ← liftM IO.getNumHeartbeats
            let linked ← withTheReader Lean.Core.Context
              (fun ctx => {ctx with initHeartbeats := started, maxHeartbeats := 100000000}) do
              Lean.Meta.withReducible do
                let a ← Lean.Meta.whnf original
                let e ← Lean.Meta.whnf expected
                if a == e then pure true else Lean.Meta.isDefEq a e
            unless linked do throwError "B754's pointwise potential differs from the original potential"
            liftM (recordBoundary "ACTUAL_B754_ORIGINAL_POTENTIAL_CHECKED")
            pure witness)
    run_tac do liftM (recordBoundary "ACTUAL_B754_POINTWISE_THEOREM_APPLIED")
    have h' := h.1 v
    change Jz (Vpot z v) = Matrix.toEuclideanLin (potMatrix z) (Jz v) at h'
    simpa only [hValue] using h'
  run_tac do liftM (recordBoundary "ACTUAL_B754_MOVING_READ_CHECKED")
  have hPotSmooth : ContDiffOn ℝ ∞ potMatrix Ω :=
    smooth_native_matrix (smooth_complex_comp hJ (smooth_complex_comp hVpot hJinv))
      (fun z hz v => by
        change J z (Vpot z (Jinv z v)) = Matrix.toEuclideanLin (potMatrix z) v
        rw [hReadPot z hz, hJRight z hz])
  run_tac do liftM (recordBoundary "ACTUAL_MOVING_POTENTIAL_READ_AND_SMOOTHNESS")
  refine ⟨hReadPot, ?_⟩
  have hNFirst (z : Z) (hz : z ∈ Ω) (i : Fin 4) :
      fderiv ℝ (fun w : Z => (N w : E5)) z (bN i, (0 : E4)) = nD i z :=
    (first_slot_derivative (fun w : Z => (N w : E5)) z.1 z.2
      ((hNSmooth.differentiableOn (by simp) z hz).differentiableAt (hΩ.mem_nhds hz))
      (bN i)).symm
  let tProd (i : Fin 4) (z : Z) :=
    S4NativeProjectedConnection.tangentProjection (N z)
      (fderiv ℝ (fun w : Z => (N w : E5)) z (bN i, (0 : E4)))
  let γProd (i : Fin 4) (z : Z) :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A b (N z) (tProd i z)
  let ΛProd (i : Fin 4) (z : Z) :=
    Matrix.kronecker (S4GrassmannConnection.connectionForm (N z) (tProd i z)) (1 : K) +
      Matrix.kronecker (1 : M) (γProd i z)
  have htProd (i : Fin 4) (z : Z) (hz : z ∈ Ω) : tProd i z = tN i z := by
    dsimp only [tProd, tN]
    rw [hNFirst z hz i]
  have hγProd (i : Fin 4) (z : Z) (hz : z ∈ Ω) : γProd i z = γG i z := by
    dsimp only [γProd, γG]
    rw [htProd i z hz]
  have hΛProd (i : Fin 4) (z : Z) (hz : z ∈ Ω) : ΛProd i z = Λmat i z := by
    dsimp only [ΛProd, Λmat]
    rw [htProd i z hz, hγProd i z hz]
  have hΓProd (i : Fin 4) : ContDiffOn ℝ ∞ (γProd i) Ω :=
    (hγ i).congr (fun z hz => hγProd i z hz)
  have hFrameProd (z : Z) (hz : z ∈ Ω) (i : Fin 4) (v : F₈) :
      (fderiv ℝ J z (bN i, (0 : E4))) v +
        Matrix.toEuclideanLin (ΛProd i z) (J z v) = J z (Γ i z v) := by
    rw [hΛProd i z hz]
    exact hFrame z hz i v
  have hSplit :=
    S4SameNativeRadialHeatTransportSplitsIntoActualSpinGauge.the_same_radial_heat_transport_is_the_original_spin_gauge_product
      E A b c r Y hr hrHalf hY N hN hNSmooth hΓProd
      Γ Rpar J Jinv hΓ hRpar hJ hJLeft hJRight hRUnit hRZero hROde hFrameProd
  obtain ⟨hAc, hVc, hSpin, Bg, Bginv, hBg, _, _, hBgInv, _, hTransport⟩ := hSplit
  run_tac do liftM (recordBoundary "ACTUAL_SPIN_GAUGE_TRANSPORT_LINKED")
  intro y hy Jy hJyValue readMat grade
  let O : Set E4 := Metric.ball (0 : E4) r
  have hO : IsOpen O := Metric.isOpen_ball
  have h0 : (0 : E4) ∈ O := Metric.mem_ball_self hr
  have hz (x : E4) (hx : x ∈ O) : (x,y) ∈ Ω := ⟨hx,hy⟩
  let ac (x : E4) := Real.cos (‖x‖ / 2)
  let vc (x : E4) := ((1 / 2 : ℝ) * Real.sinc (‖x‖ / 2)) •
    ((S4StereographicMetric.conformalFactor y)⁻¹ • S4StereographicMetric.ambientDerivative c y x)
  have hCenter := S4SameNormalCenterIdentityHeatTrace.same_normal_center_has_its_original_identity_heat_trace
    E A b c y N hN
  obtain ⟨hp, _, ⟨centerBasis, _, hOrient, hRound⟩, _⟩ := hCenter
  let spin (x : E4) : M := ac x • (1 : M) + S4AmbientClifford.G (vc x) * S4AmbientClifford.G (N (0,y) : E5)
  let Rn (x : E4) : W := Matrix.kronecker (spin x) (Bg (x,y))
  let Rni (x : E4) : W := Matrix.kronecker (spin x)ᴴ (Bginv (x,y))
  have hTransportSlice (x : E4) (hx : x ∈ O) (v : H) :
      J (x,y) (Rpar (x,y) (Jinv (0,y) v)) = Matrix.toEuclideanLin (Rn x) v ∧
      J (0,y) ((Rpar (x,y)).adjoint (Jinv (x,y) v)) = Matrix.toEuclideanLin (Rni x) v := by
    simpa only [Rn, Rni, spin, hp, ac, vc] using hTransport (x,y) (hz x hx) v
  have hAdjoint : ContDiffOn ℝ ∞ (fun z => (Rpar z).adjoint) Ω :=
    ((starL' ℝ : M₈ ≃L[ℝ] M₈).toContinuousLinearMap.contDiff.comp_contDiffOn hRpar)
  have hRn : ContDiffOn ℝ ∞ Rn O :=
    smooth_native_matrix
      (smooth_complex_comp (first_slot_smooth hJ hy)
        (smooth_complex_comp (first_slot_smooth hRpar hy) contDiffOn_const))
      (fun x hx v => (hTransportSlice x hx v).1)
  have hRni : ContDiffOn ℝ ∞ Rni O :=
    smooth_native_matrix
      (smooth_complex_comp contDiffOn_const
        (smooth_complex_comp (first_slot_smooth hAdjoint hy) (first_slot_smooth hJinv hy)))
      (fun x hx v => (hTransportSlice x hx v).2)
  have hFrameSlice (x : E4) (hx : x ∈ O) (i : Fin 4) (v : F₈) :
      (fderiv ℝ (fun t : E4 => J (t,y)) x (bN i)) v +
          Matrix.toEuclideanLin (Λmat i (x,y)) (J (x,y) v) = J (x,y) (Γ i (x,y) v) := by
    rw [first_slot_congr hO hY hy hJ (fun _ _ => rfl) hx (bN i)]
    exact hFrame (x,y) (hz x hx) i v
  have hCoordJet :=
    S4SameRadialOperatorInItsActualCenterBasis.the_same_local_radial_jet_uses_its_actual_fixed_center_matrix_basis
      O hO h0 (fun x => J (x,y)) (fun x => Jinv (x,y)) Jy (fun v => DFunLike.congr_fun hJyValue v)
      (fun x hx => hJLeft (x,y) (hz x hx)) (fun x hx => hJRight (x,y) (hz x hx))
      (fun i x => Γ i (x,y)) (fun x => Rpar (x,y)) (fun x => Vpot (x,y))
      (fun i x => Λmat i (x,y)) Rn Rni (fun x => potMatrix (x,y))
      (first_slot_smooth hJ hy)
      (fun i => ⟨first_slot_smooth (hΓ i) hy, first_slot_smooth (hΛ i) hy⟩)
      (first_slot_smooth hRpar hy) (first_slot_smooth hVpot hy) hRn hRni (first_slot_smooth hPotSmooth hy)
      hFrameSlice hTransportSlice (fun x hx => hReadPot (x,y) (hz x hx))
      (fun x => aN (x,y)) (fun i j x => giN i j (x,y)) (fun k i j x => lcN k i j (x,y))
      (first_slot_smooth haN hy) (fun x hx => haNNe (x,y) (hz x hx))
      (fun i j => first_slot_smooth (hGi i j) hy) (fun k i j => first_slot_smooth (hLc k i j) hy)
  run_tac do liftM (recordBoundary "ACTUAL_FIXED_CENTER_MATRIX_JETS_LINKED")
  let Aₛ (i : Fin 4) (x : E4) : M₈ :=
    (Rpar (x,y)).adjoint * (fderiv ℝ (fun t : E4 => Rpar (t,y)) x (bN i) + Γ i (x,y) * Rpar (x,y))
  let Lₛ (x : E4) : M₈ := ∑ i : Fin 4, ∑ j : Fin 4, giN i j (x,y) •
    (fderiv ℝ (Aₛ j) x (bN i) + ((aN (x,y))⁻¹ * fderiv ℝ (fun t : E4 => aN (t,y)) x (bN i)) • Aₛ j x +
      ((aN (x,y))⁻¹ * fderiv ℝ (fun t : E4 => aN (t,y)) x (bN j)) • Aₛ i x -
      ∑ k : Fin 4, lcN k i j (x,y) • Aₛ k x)
  have hAr (i : Fin 4) : ContDiffOn ℝ ∞ (Ar i) Ω :=
    hAdjoint.mul ((direction_smooth hΩ hRpar (bN i,0)).add ((hΓ i).mul hRpar))
  have hAeq (i : Fin 4) : EqOn (Aₛ i) (fun x => Ar i (x,y)) O := by
    intro x hx
    dsimp only [Aₛ, Ar, d]
    rw [first_slot_congr hO hY hy hRpar (fun _ _ => rfl) hx (bN i)]
  have hLeq : EqOn Lₛ (fun x => Lrad (x,y)) O := by
    intro x hx
    have hDA (i j : Fin 4) : fderiv ℝ (Aₛ j) x (bN i) = d i (Ar j) (x,y) :=
      first_slot_congr hO hY hy (hAr j) (hAeq j) hx (bN i)
    have hDa (i : Fin 4) : fderiv ℝ (fun t : E4 => aN (t,y)) x (bN i) = dR i aN (x,y) :=
      first_slot_congr hO hY hy haN (fun _ _ => rfl) hx (bN i)
    have hAt (i : Fin 4) : Aₛ i x = Ar i (x,y) := hAeq i hx
    simp only [Lₛ, Lrad, hDA, hDa, hAt]
  have hVr : ContDiffOn ℝ ∞ Vr Ω := (hAdjoint.mul hVpot).mul hRpar
  have hLapVr :
      (∑ i : Fin 4, fderiv ℝ (fun x : E4 => fderiv ℝ (fun t : E4 => Vr (t,y)) x (bN i)) 0 (bN i)) =
        dLap Vr (0,y) :=
    Finset.sum_congr rfl (fun i _ => second_first_slot_derivative hO hY hy hVr (fun _ _ => rfl) h0 (bN i))
  have hLapL :
      (∑ i : Fin 4, fderiv ℝ (fun x : E4 => fderiv ℝ Lₛ x (bN i)) 0 (bN i)) = dLap Lrad (0,y) :=
    Finset.sum_congr rfl (fun i _ => second_first_slot_derivative hO hY hy hLrad hLeq h0 (bN i))
  have hLapReadVr := (congrArg readMat hLapVr.symm).trans hCoordJet.2.2.2.2.2.1
  have hLapReadL := (congrArg readMat hLapL.symm).trans hCoordJet.2.2.2.2.2.2
  run_tac do liftM (recordBoundary "ORIGINAL_PRODUCT_LAPLACIANS_IDENTIFIED")
  have hOutward := S4NativeClifford.OutwardVolume.native_outward_volume (N (0,y)) centerBasis hOrient hRound
  have hTrace :=
    S4ActualRadialSpinFiltrationKillsLinearIdentityHeatJets.the_actual_radial_spin_gauge_linear_heat_jets_have_zero_supertrace
      (N (0,y)) centerBasis hOrient hRound O hO (fun x => N (x,y)) ac vc (fun x => Bg (x,y)) (fun x => Bginv (x,y))
      (first_slot_smooth hAc hy) (first_slot_smooth hVc hy) (first_slot_smooth hBg hy)
      (fun x hx => by simpa only [hp, vc] using (hSpin (x,y) (hz x hx)).1)
      (fun x hx => by simpa only [hp, ac, vc] using (hSpin (x,y) (hz x hx)).2)
      (fun x hx => hBgInv (x,y) (hz x hx))
      (fun i x => nD i (x,y)) (fun i x => γG i (x,y)) (fun i j x => FG i j (x,y))
      (fun x => aN (x,y)) (fun i j x => giN i j (x,y)) (fun k i j x => lcN k i j (x,y))
      (fun i x hx => sphere_derivative_tangent
        (((first_slot_smooth hNSmooth hy).differentiableOn (by simp) x hx).differentiableAt (hO.mem_nhds hx)) (bN i))
      hCoordJet.1 hCoordJet.2.1 hCoordJet.2.2.1
  rw [hLapReadVr, hLapReadL]
  simpa only [grade, hOutward] using hTrace.2 0 h0

run_cmd recordBoundary "ORIGINAL_TRACE_THEOREM_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNormalLinearHeatJetTracesVanish
