import KnotHolonomy.ProofExecution20261113.S4SameProjectedGaussianEikonalCancellation
import KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianHeatCoefficientRecurrence
import KnotHolonomy.ProofExecution20261113.S4JointPhysicalNormalInverse
import KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianCrossTerm
import KnotHolonomy.ProofExecution20261113.NativeNormalHeatKernelEmbedding
import KnotHolonomy.ProofExecution20261113.S4ActualJointNormalHeatGeometry
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B657_R2:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c17f4daaf97f_B657_R2_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B657_R2" then
    IO.FS.withFile "B657_R2_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

namespace KnotHolonomy.ProofExecution20261113.S4ActualJointGaussianParametrix

universe u

run_cmd recordBoundary "BEGIN"

private theorem finite_telescope {F : Type*} [AddCommGroup F] [Module ℝ F]
    (a b c : ℕ → F) (k : ℕ) {t : ℝ} (ht : t ≠ 0) (h0 : c 0 = 0)
    (hs : ∀ j : ℕ, c (j + 1) + ((j + 1 : ℕ) : ℝ) • a (j + 1) = -b j) :
    (∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • a j) +
      (∑ j ∈ Finset.range (k + 1), t ^ j • b j) +
      t⁻¹ • (∑ j ∈ Finset.range (k + 1), t ^ j • c j) = t ^ k • b k := by
  have hD :
      (∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • a j) =
      ∑ j ∈ Finset.range k, t ^ j • (((j + 1 : ℕ) : ℝ) • a (j + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.add_sub_cancel, smul_smul]
    exact Finset.sum_congr rfl (fun j _ => by rw [mul_comm])
  have hC : t⁻¹ • (∑ j ∈ Finset.range (k + 1), t ^ j • c j) =
      ∑ j ∈ Finset.range k, t ^ j • c (j + 1) := by
    rw [Finset.sum_range_succ', h0, smul_zero, add_zero, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [smul_smul, pow_succ, mul_comm (t ^ j) t, ← mul_assoc, inv_mul_cancel₀ ht, one_mul])
  rw [hD, hC, Finset.sum_range_succ (f := fun j => t ^ j • b j)]
  have hCancel :
      (∑ j ∈ Finset.range k, t ^ j • c (j+1)) +
        (∑ j ∈ Finset.range k, t ^ j • (((j+1 : ℕ) : ℝ) • a (j+1))) =
      -(∑ j ∈ Finset.range k, t ^ j • b j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [← smul_add, hs j, smul_neg])
  calc
    _ = ((∑ j ∈ Finset.range k, t ^ j • c (j+1)) +
          (∑ j ∈ Finset.range k, t ^ j • (((j+1 : ℕ) : ℝ) • a (j+1)))) +
          (∑ j ∈ Finset.range k, t ^ j • b j) + t ^ k • b k := by abel
    _ = _ := by rw [hCancel, neg_add_cancel, zero_add]

private theorem smooth_finite_linear_readout
    {I Z M : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ω : Set Z} {z : Z}
    (L : (Z → M) → Z → M)
    (hL : ∀ (f g : Z → M), ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
      ∀ a b : ℝ, L (fun y => a • f y + b • g y) z = a • L f z + b • L g z)
    (s : Finset I) (a : I → ℝ) (f : I → Z → M)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω) :
    L (fun y => ∑ i ∈ s, a i • f i y) z = ∑ i ∈ s, a i • L (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using hL (fun _ => (0 : M)) (fun _ => (0 : M)) contDiffOn_const contDiffOn_const 0 0
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hs : ContDiffOn ℝ ∞ (fun y => ∑ j ∈ s, a j • f j y) Ω :=
        ContDiffOn.sum (fun j _ => (hf j).const_smul (a j))
      simpa only [one_smul, ih] using hL (f i) (fun y => ∑ j ∈ s, a j • f j y) (hf i) hs (a i) 1

private theorem differential_linear_readout
    {Z M : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ω : Set Z} (hΩ : IsOpen Ω) {z : Z} (hz : z ∈ Ω) (v : Z) (L : M →ₗ[ℝ] M)
    (f g : Z → M) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) (a b : ℝ) :
    fderiv ℝ (fun y => a • f y + b • g y) z v + L (a • f z + b • g z) =
      a • (fderiv ℝ f z v + L (f z)) + b • (fderiv ℝ g z v + L (g z)) := by
  have hfd := ((hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hgd := ((hg.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h := (hfd.const_smul a).add (hgd.const_smul b)
  have hs : fderiv ℝ (fun y => a • f y + b • g y) z = _ := h.fderiv
  rw [hs]
  simp only [add_apply, smul_apply, map_add,
    LinearMap.map_smul, smul_add]
  abel

private abbrev Joint4 := E4 × E4
private abbrev Coord4 := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev ChiralPair := WithLp 2 (Coord4 × Coord4)
private abbrev Rank8 := EuclideanSpace ℂ (Fin 8)
private abbrev RankOp := Rank8 →L[ℂ] Rank8

private theorem positive_ambient_pair (n : ℕ)
    (G : ChiralPair →L[ℂ] EuclideanSpace ℂ (Fin (n+n)))
    (H : EuclideanSpace ℂ (Fin (n+n)) →L[ℂ] ChiralPair)
    (h : ∀ x, H (G x) = x) : 0 < n+n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst n
  obtain ⟨x, y, hxy⟩ : ∃ x y : ChiralPair, x ≠ y := exists_pair_ne ChiralPair
  have hGxy : G x = G y := by
    apply WithLp.ofLp_injective 2
    funext i
    exact Fin.elim0 (show Fin 0 from i)
  exact hxy ((h x).symm.trans ((congrArg H hGxy).trans (h y)))

private def evalRank (q : Rank8) : RankOp →L[ℂ] Rank8 :=
  ContinuousLinearMap.apply ℂ Rank8 (E := Rank8) q

private theorem smooth_on_left_slice
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set Joint4} {V : Set E4} (y : E4) {Q : Joint4 → F}
    (hQ : ContDiffOn ℝ ∞ Q Ω) (hV : MapsTo (fun x => (x,y)) V Ω) :
    ContDiffOn ℝ ∞ (fun x => Q (x,y)) V :=
  hQ.comp (contDiff_id.prodMk contDiff_const).contDiffOn hV

private def phaseSymbol (Ac : Bool → Fin 4 → E4 → Coord4 →L[ℂ] Coord4)
    (φ : E4 → ℝ) (x : E4) (v : ChiralPair) : ChiralPair :=
  WithLp.toLp 2
    (∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) • Ac true i x (WithLp.ofLp v).2,
     ∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) • Ac false i x (WithLp.ofLp v).1)

private def radialReadout (Γ : Fin 4 → Joint4 → RankOp) (z : Joint4) : RankOp :=
  ∑ i : Fin 4, z.1 i • Γ i z

private def radialOperator (Γ : Fin 4 → Joint4 → RankOp) (δ : E4 → ℝ)
    (Q : Joint4 → RankOp) (z : Joint4) : RankOp :=
  fderiv ℝ Q z (z.1, (0 : E4)) + radialReadout Γ z * Q z + δ z.1 • Q z

private theorem radialOperator_linear {Ω : Set Joint4} (hΩ : IsOpen Ω)
    (Γ : Fin 4 → Joint4 → RankOp) (δ : E4 → ℝ)
    (Q₁ Q₂ : Joint4 → RankOp) (hQ₁ : ContDiffOn ℝ ∞ Q₁ Ω) (hQ₂ : ContDiffOn ℝ ∞ Q₂ Ω)
    (s t : ℝ) {z : Joint4} (hz : z ∈ Ω) :
    radialOperator Γ δ (fun y => s • Q₁ y + t • Q₂ y) z =
      s • radialOperator Γ δ Q₁ z + t • radialOperator Γ δ Q₂ z := by
  let L : RankOp →ₗ[ℝ] RankOp :=
    { toFun := fun q => radialReadout Γ z * q + δ z.1 • q
      map_add' := fun q r => by
        simp only [mul_add, smul_add]
        abel
      map_smul' := fun a q => by
        have hmul : radialReadout Γ z * (a • q) = a • (radialReadout Γ z * q) := by
          apply ContinuousLinearMap.ext
          intro v
          exact (radialReadout Γ z).map_smul_of_tower a (q v)
        simp only [RingHom.id_apply, hmul, smul_add, smul_smul]
        rw [mul_comm (δ z.1) a] }
  simpa only [radialOperator, L, LinearMap.coe_mk, AddHom.coe_mk, add_assoc] using
    differential_linear_readout hΩ hz (z.1, (0 : E4)) L Q₁ Q₂ hQ₁ hQ₂ s t

run_cmd recordBoundary "FINITE_COEFFICIENT_ALGEBRA_AND_LEFT_SLICE_CALCULUS"

private theorem finite_evaluated_recurrence
    {M V : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Set Joint4} {z : Joint4}
    (P T : (Joint4 → M) → Joint4 → M)
    (hP : ∀ f g : Joint4 → M, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
      ∀ a b : ℝ, P (fun y => a • f y + b • g y) z = a • P f z + b • P g z)
    (hT : ∀ f g : Joint4 → M, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
      ∀ a b : ℝ, T (fun y => a • f y + b • g y) z = a • T f z + b • T g z)
    (U : ℕ → Joint4 → M) (hU : ∀ j, ContDiffOn ℝ ∞ (U j) Ω)
    (eval : M →L[ℝ] V) (k : ℕ) {t : ℝ} (ht : t ≠ 0)
    (h0 : T (U 0) z = 0)
    (hSucc : ∀ j : ℕ, T (U (j+1)) z + ((j+1 : ℕ) : ℝ) • U (j+1) z = -P (U j) z) :
    let Q := fun y => ∑ j ∈ Finset.range (k+1), t ^ j • U j y
    (∑ j ∈ Finset.range (k+1), ((j : ℝ) * t ^ (j-1)) • eval (U j z)) +
      eval (P Q z) + t⁻¹ • eval (T Q z) = t ^ k • eval (P (U k) z) := by
  intro Q
  have hp : P Q z = ∑ j ∈ Finset.range (k+1), t ^ j • P (U j) z :=
    smooth_finite_linear_readout P hP (Finset.range (k+1)) (fun j => t ^ j) U hU
  have htr : T Q z = ∑ j ∈ Finset.range (k+1), t ^ j • T (U j) z :=
    smooth_finite_linear_readout T hT (Finset.range (k+1)) (fun j => t ^ j) U hU
  have heval0 : eval (T (U 0) z) = 0 := by rw [h0, map_zero]
  have hevalSucc (j : ℕ) :
      eval (T (U (j+1)) z) + ((j+1 : ℕ) : ℝ) • eval (U (j+1) z) =
        -eval (P (U j) z) := by
    simpa only [map_add, map_smul, map_neg] using congrArg eval (hSucc j)
  rw [hp, htr, map_sum, map_sum]
  simp only [map_smul]
  exact finite_telescope (fun j => eval (U j z)) (fun j => eval (P (U j) z))
    (fun j => eval (T (U j) z)) k ht heval0 hevalSucc

private theorem combine_gaussian_residual
    {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (L C : (X → V) → V) {Sc Qc : X → V} {t g : ℝ} {k : ℕ}
    {lhs St Pq Tq Pk : V}
    (hBefore : lhs = g • (St + L Sc - t⁻¹ • C Sc))
    (hSc : Sc = Qc) (hSquare : L Qc = Pq) (hCross : -(C Qc) = Tq)
    (hSum : St + Pq + t⁻¹ • Tq = t ^ k • Pk) :
    lhs = (g * t ^ k) • Pk := by
  have hSign : C Qc = -Tq := neg_eq_iff_eq_neg.mp hCross
  rw [hSc, hSquare, hSign, smul_neg, sub_neg_eq_add, hSum, smul_smul] at hBefore
  exact hBefore

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
private theorem gaussian_at_same_cap_center :
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
let VP := TwistedPlus E;
let VM := TwistedMinus E;
∀ n : ℕ,
  let C := EuclideanSpace ℂ (Fin n);
  let F := EuclideanSpace ℂ (Fin (n+n));
  ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
    (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (P : S4 → F →L[ℂ] F),
    (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
    (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) =
      Xi (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
      (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
      (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
    ∀ (a b : S4) (c : Bool),
      let Uplus := S4LocalTwistedCharts.plusBase E a b;
      let Uminus := S4LocalTwistedCharts.minusBase E a b;
      let O := sphereMap c ⁻¹' (Uplus ∩ Uminus);
      let B := Fin 2 × Fin 2;
      let C₄ := EuclideanSpace ℂ B;
      let p := sphereMap c;
      let cp := fun (j : B) (y : S4) =>
        ((S4LocalTwistedCharts.plusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
      let cm := fun (j : B) (y : S4) =>
        ((S4LocalTwistedCharts.minusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
      let coordP := fun (y : S4) (z : TwistedPlus E y) =>
        (WithLp.toLp 2 (fun j : B => inner ℂ (cp j y) z) : C₄);
      let coordM := fun (y : S4) (z : TwistedMinus E y) =>
        (WithLp.toLp 2 (fun j : B => inner ℂ (cm j y) z) : C₄);
      let invP := fun (y : S4) (z : C₄) => ∑ j : B, z j • cp j y;
      let invM := fun (y : S4) (z : C₄) => ∑ j : B, z j • cm j y;
      let Pair := WithLp 2 (C₄ × C₄);
      let CM := C₄ →L[ℂ] C₄;
      let q := fun x : E4 => (conformalFactor x ^ 2)⁻¹;
      let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i);
      let d := fun (b₀ z : S4) => InnerProductGeometry.angle (b₀ : E5) (z : E5);
      ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM)
        (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair),
        (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) → (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
        (∀ i (x : E4) (v : C₄),
          Ac false i x v = (∑ j : B, v j • coordM (p x)
            (twistedCliffordPlus E (p x) (q x • Y i x) (cp j (p x)))) ∧
          Ac true i x v = (∑ j : B, v j • coordP (p x)
            (twistedCliffordMinus E (p x) (q x • Y i x) (cm j (p x))))) →
        ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ H O →
        (∀ x ∈ O, ∀ z w : C₄, G x (WithLp.toLp 2 (z,w)) =
          Xi (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) →
        (∀ x ∈ O, ∀ z w : C, H x (Xi (WithLp.toLp 2 (z,w))) =
          WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) →
        ∀ (p₀ : S4) (_e₀ : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E5))ᗮ) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
        let cap := {z : S4 | d p₀ z < ρ};
        cap ⊆ Set.range p →
        let φ := fun x : E4 => (d p₀ (p x)) ^ 2 / 4;
        let act := fun (s : Bool) (ψ : E4 → C₄) (x : E4) =>
          (∑ i : Fin 4, Ac s i x (fderiv ℝ ψ x (S4StereographicMetric.basis i))) + Bc s x (ψ x);
        let Dloc := fun (ψ : E4 → Pair) (x : E4) =>
          (WithLp.toLp 2
            (act true (fun y => (WithLp.ofLp (ψ y)).2) x,
             act false (fun y => (WithLp.ofLp (ψ y)).1) x) : Pair);
        let Dp := fun (f : E4 → F) (x : E4) => G x (Dloc (fun y => H y (f y)) x);
        let M := fun (x : E4) (z : F) =>
          let w := WithLp.ofLp (H x z)
          G x (WithLp.toLp 2
            (∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) • Ac true i x w.2,
             ∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) • Ac false i x w.1));
        ∀ center ∈ O ∩ p ⁻¹' cap,
          ∀ (k : ℕ) (columns : ℕ → E4 → F),
            (∀ j ≤ k, ContDiffOn ℝ ∞ (columns j) (p ⁻¹' cap)) →
            (∀ j ≤ k, ∀ x ∈ p ⁻¹' cap, P (p x) (columns j x) = columns j x) →
            let gauss := fun (t : ℝ) (x : E4) =>
              ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ x) / t)
            let series := fun (t : ℝ) (x : E4) =>
              ∑ j ∈ Finset.range (k + 1), (t ^ j) • columns j x
            let seriesTime := fun (t : ℝ) (x : E4) =>
              ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • columns j x
            let heat := fun (t : ℝ) (x : E4) => gauss t x • series t x
            ∀ (t : ℝ), 0 < t →
              let dt := gauss t center • (((-2) / t + φ center / t ^ 2) • series t center + seriesTime t center)
              let cross := M center (Dp (series t) center) + Dp (fun y => M y (series t y)) center;
              HasDerivAt (fun τ => heat τ center) dt t ∧
              dt + Dp (Dp (heat t)) center =
                gauss t center • (seriesTime t center + Dp (Dp (series t)) center -
                  t⁻¹ • ((2 : ℝ) • series t center + cross)) := by
  intro S4 E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro VP VM n C F IP IM JP JM Xi P hJP hJM hP hIPSm hIMSm hJPSm hJMSm
    a b c Uplus Uminus O B C₄ p cp cm coordP coordM invP invM Pair CM q Y d
    Ac Bc G H hAc hBc hColumns hGSmooth hHSmooth hG hH
    p₀ e₀ ρ hρ hHalf cap hCover φ act Dloc Dp M center hc
    k columns hSmooth hProject gauss series seriesTime heat t ht dt cross
  obtain ⟨r₀, hr₀, hball, _, _, hHeat⟩ :=
    S4SameProjectedGaussianEikonalCancellation.physical_gaussian_cancels_the_second_inverse_time_term_on_the_same_native_projection
      E n IP IM JP JM Xi P hJP hJM hP hIPSm hIMSm hJPSm hJMSm a b c
      Ac Bc G H hAc hBc hColumns hGSmooth hHSmooth hG hH p₀ e₀ ρ hρ hHalf hCover center hc
  have hSub : Metric.ball center r₀ ⊆ p ⁻¹' cap := fun _ h => (hball h).2
  exact (hHeat k columns (fun j hj => (hSmooth j hj).mono hSub)
    (fun j hj _ hx => hProject j hj _ (hSub hx)) t ht center (Metric.mem_ball_self hr₀)).2

run_cmd recordBoundary "B648_OPAQUE_FIXED_CAP_ANALYTIC_ADAPTER"


private def parametrixClaim : Prop :=
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let VP := TwistedPlus E;
    let VM := TwistedMinus E;
    ∀ n : ℕ,
      let Camb := EuclideanSpace ℂ (Fin n);
      let Famb := EuclideanSpace ℂ (Fin (n+n));
      ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] Camb) (IM : (p : S4) → VM p →ₗᵢ[ℂ] Camb)
        (JP : (p : S4) → Camb →ₗ[ℂ] VP p) (JM : (p : S4) → Camb →ₗ[ℂ] VM p)
        (XiAmb : WithLp 2 (Camb × Camb) ≃ₗᵢ[ℂ] Famb) (P : S4 → Famb →L[ℂ] Famb),
        (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
        (∀ p (y z : Camb), P p (XiAmb (WithLp.toLp 2 (y,z))) =
          XiAmb (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
    ∀ (a b : S4) (c : Bool),
    let Uplus := S4LocalTwistedCharts.plusBase E a b
    let Uminus := S4LocalTwistedCharts.minusBase E a b
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let cm := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let coordP := fun (q : S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Y i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Y i x))
    let invP := fun (q : S4) (v : C) => ∑ j : B, v j • cp j q
    let invM := fun (q : S4) (v : C) => ∑ j : B, v j • cm j q
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) → (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x))))) →
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) →
      ∀ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ H O →
      (∀ x ∈ O, ∀ u : Pair, H x (G x u) = u) →
      (∀ x ∈ O, (G x).comp (H x) = P (p x)) →
      (∀ x ∈ O, ∀ z w : C, G x (WithLp.toLp 2 (z,w)) =
        XiAmb (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) →
      (∀ x ∈ O, ∀ z w : Camb, H x (XiAmb (WithLp.toLp 2 (z,w))) =
        WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) →
      let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
      let Dloc := fun (f : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (act true (fun y => (WithLp.ofLp (f y)).2) x,
           act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
      let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
      let F₈ := EuclideanSpace ℂ (Fin 8)
      let M₈ := F₈ →L[ℂ] F₈
      let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
        (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)))
      let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
        (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx)
      let Xiₗ := Xi.toContinuousLinearEquiv.toContinuousLinearMap
      let Xiᵢ := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let Z := E4 × E4
      let normRead := fun (y x : E4) => (conformalFactor y)⁻¹ • ambientDerivative c y x
      let normalValue := fun (z : Z) =>
        Real.cos ‖z.1‖ • (p z.2 : E5) + Real.sinc ‖z.1‖ • normRead z.2 z.1
      let physicalRead := fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q
        else RoundS4CyclicGeometry.chartZeroOPH q
      let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
      let aVol := fun x : E4 => (Real.sqrt (J x))⁻¹
      let δ := fun x : E4 => (2 * J x)⁻¹ * fderiv ℝ J x x
      let φ := fun (w : Z) => (InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5)) ^ 2 / 4
      let gauss := fun (t : ℝ) (w : Z) =>
        ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ w) / t)
      ∀ y₀ ∈ O,
        ∃ (r R : ℝ) (N : Z → S4),
          0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
          (∀ z : Z, (N z : E5) = normalValue z) ∧
          let Ba := Metric.ball (0 : E4) r
          let Y := Metric.ball y₀ R
          let Ω := Ba ×ˢ Y
          let F := fun z : Z => physicalRead (N z)
          let S := fun z : Z => (F z, z.2)
          let V := S '' Ω
          IsOpen V ∧ ContDiffOn ℝ ∞ F Ω ∧
          V = {w : Z | w.2 ∈ Y ∧ InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5) < r} ∧
          (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ p (F z) = N z ∧ φ (S z) = ‖z.1‖ ^ 2 / 4) ∧
          (∀ y ∈ Y, S (0, y) = (y, y)) ∧
          ∃ (Linv : Z → Z) (Γ : Fin 4 → Z → M₈) (Pnorm : (Z → M₈) → Z → M₈)
            (Rpar : Z → M₈) (U : ℕ → Z → M₈),
            ContDiffOn ℝ ∞ Linv V ∧
            (∀ z ∈ Ω, Linv (S z) = z) ∧
            (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) ∧
            (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) ∧
            (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) ∧
            (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : Pair,
              let v := WithLp.ofLp u
              let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4))
              Γ i z (Xi u) = Xi (WithLp.toLp 2
                (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
                 ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z))))) ∧
            (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ (Pnorm Q) Ω) ∧
            ContDiffOn ℝ ∞ Rpar Ω ∧
            (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧
              Rpar z * (Rpar z).adjoint = (1 : M₈) ∧
              fderiv ℝ Rpar z (z.1, (0 : E4)) =
                -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) ∧
            (∀ y ∈ Y, Rpar (0, y) = (1 : M₈)) ∧
            (∀ j, ContDiffOn ℝ ∞ (U j) Ω) ∧
            (∀ z : Z, U 0 z = aVol z.1 • Rpar z) ∧
            (∀ (j : ℕ) (z : Z),
              U (j + 1) z = aVol z.1 • (Rpar z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
                ((Rpar (s • z.1, z.2)).adjoint *
                  (((aVol (s • z.1))⁻¹ : ℝ) • Pnorm (U j) (s • z.1, z.2)))))) ∧
            let T := fun (Q : Z → M₈) (z : Z) =>
              fderiv ℝ Q z (z.1, (0 : E4)) +
                (∑ i : Fin 4, z.1 i • Γ i z) * Q z + δ z.1 • Q z
            (∀ z ∈ Ω, T (U 0) z = 0) ∧
            (∀ (j : ℕ) z, z ∈ Ω →
              T (U (j + 1)) z + ((j + 1 : ℕ) : ℝ) • U (j + 1) z = -Pnorm (U j) z) ∧
            let kernel := fun (Q : Z → M₈) (w : Z) =>
              (G w.1).comp (Xiᵢ.comp ((Q (Linv w)).comp (Xiₗ.comp (H w.2))))
            (∀ j, ContDiffOn ℝ ∞ (kernel (U j)) V ∧
              ContDiffOn ℝ ∞ (kernel (Pnorm (U j))) V) ∧
            (∀ y ∈ Y, kernel (U 0) (y, y) = P (p y)) ∧
            (∀ (j : ℕ) (w : Z), w ∈ V → ∀ v : Famb,
              P (p w.1) (kernel (U j) w v) = kernel (U j) w v ∧
              kernel (U j) w (P (p w.2) v) = kernel (U j) w v) ∧
            (∀ (Q : Z → M₈), ContDiffOn ℝ ∞ Q Ω → ∀ w ∈ V, ∀ v : Famb,
              let column := fun x : E4 => kernel Q (x, w.2) v
              Dp (Dp column) w.1 = kernel (Pnorm Q) w v) ∧
            ∀ (k : ℕ) (t : ℝ), 0 < t → ∀ w ∈ V, ∀ v : Famb,
              let series := fun (s : ℝ) (w' : Z) =>
                ∑ j ∈ Finset.range (k + 1), (s ^ j) • kernel (U j) w' v
              let dt := (gauss t w) •
                (((-2) / t + φ w / t ^ 2) • series t w +
                  ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • kernel (U j) w v)
              let heat := fun (s : ℝ) (w' : Z) => gauss s w' • series s w'
              let slice := fun x : E4 => heat t (x, w.2)
              HasDerivAt (fun s : ℝ => heat s w) dt t ∧
              dt + Dp (Dp slice) w.1 = (gauss t w * t ^ k) • kernel (Pnorm (U k)) w v

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
private theorem proveExactParametrix : parametrixClaim.{u} := by
  unfold parametrixClaim
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro hA hC hMetric VP VM n Camb Famb IP IM JP JM XiAmb P
    hJP hJM hP hIPSm hIMSm hJPSm hJMSm a b c Uplus Uminus p O B C CM Pair Yvec gInv
    cp cm coordP coordM DP DM γP γM invP invM
    Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue
    act Dloc Dp F₈ M₈ idx Xi XiL XiI Z normRead normalValue physicalRead J aVol δ φ gauss y₀ hy₀
  have hO : IsOpen O :=
    ((Bundle.Trivialization.open_baseSet (S4LocalTwistedCharts.plusChart a)).inter
      (Bundle.Trivialization.open_baseSet (S4LocalTwistedCharts.fundamentalChart E b))).inter
        ((Bundle.Trivialization.open_baseSet (S4LocalTwistedCharts.minusChart a)).inter
          (Bundle.Trivialization.open_baseSet (S4LocalTwistedCharts.fundamentalChart E b)))
      |>.preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  have hn : 0 < n+n := positive_ambient_pair n (G y₀) (H y₀) (hHG y₀ hy₀)
  obtain ⟨r, R, N, hr, hrHalf, hR, hN, hF, hV, hYO, hChart, hSlice, hCaps,
      Linv, Γ, hI, hIL, hIR, hDiag, hΓ, hSkew, hΓValue, hΓRadial⟩ :=
    S4ActualJointNormalHeatGeometry.actual_joint_heat_chart_supplies_the_same_caps_inverse_and_rank_eight_radial_connection
      E A hA hC hMetric a b c y₀ hy₀
  refine ⟨r, R, N, hr, hrHalf, hR, hN, ?_⟩
  intro Ba Y Ω F S V
  have hY : IsOpen Y := Metric.isOpen_ball
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have hForward (z : Z) (hz : z ∈ Ω) : p (F z) = N z := (hChart z hz).2.1
  have hDistanceNormal (z : Z) (hz : z ∈ Ω) :
      InnerProductGeometry.angle (p z.2 : E5) (N z : E5) = ‖z.1‖ :=
    (hChart z hz).2.2
  have hVcap : V = {w : Z | w.2 ∈ Y ∧ InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5) < r} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hDistance : InnerProductGeometry.angle (p z.2 : E5) (p (F z) : E5) = ‖z.1‖ := by
        rw [hForward z hz, hDistanceNormal z hz]
      refine ⟨hz.2, ?_⟩
      change InnerProductGeometry.angle (p z.2 : E5) (p (F z) : E5) < r
      rw [hDistance]
      simpa [Ba, Metric.mem_ball, dist_zero_right] using hz.1
    · intro hw
      have hy : w.2 ∈ Y := hw.1
      have hx : w.1 ∈ p ⁻¹' {q : S4 | InnerProductGeometry.angle (p w.2 : E5) (q : E5) < r} := hw.2
      have hImage : (fun x : E4 => F (x,w.2)) '' Ba =
          p ⁻¹' {q : S4 | InnerProductGeometry.angle (p w.2 : E5) (q : E5) < r} :=
        (hCaps w.2 hy).2.2.2.2.1
      rw [← hImage] at hx
      obtain ⟨x, hx, hfx⟩ := hx
      exact ⟨(x,w.2), ⟨hx,hy⟩, Prod.ext hfx rfl⟩
  have hVfst : MapsTo (Prod.fst : Z → E4) V O := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hChart z hz).1
  have hVsnd : MapsTo (Prod.snd : Z → E4) V O := by
    rintro _ ⟨z, hz, rfl⟩
    change z.2 ∈ O
    exact hYO hz.2
  have hFmap : MapsTo F Ω O := fun z hz => (hChart z hz).1
  have hYmap : MapsTo (Prod.snd : Z → E4) Ω O := fun z hz => hYO hz.2
  have hPhase : ∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ p (F z) = N z ∧ φ (S z) = ‖z.1‖ ^ 2 / 4 := by
    intro z hz
    refine ⟨hFmap hz, hYmap hz, (hChart z hz).2.1, ?_⟩
    change InnerProductGeometry.angle (p z.2 : E5) (p (F z) : E5) ^ 2 / 4 = ‖z.1‖ ^ 2 / 4
    rw [hForward z hz, hDistanceNormal z hz]
  refine ⟨hV, hF, hVcap, hPhase, (fun y hy => (hDiag y hy).2.1), ?_⟩
  run_tac do liftM (recordBoundary "SAME_JOINT_CAP_IMAGE_AND_NORMAL_GEOMETRY")
  let kernel (Q : Z → M₈) (w : Z) : Famb →L[ℂ] Famb :=
    (G w.1).comp (XiI.comp ((Q (Linv w)).comp (XiL.comp (H w.2))))
  let Kp (u : E4 → ℝ) (x : E4) (v : Famb) := G x (phaseSymbol Ac u x (H x v))
  obtain ⟨Pnorm, hPnorm, _hPlocal, hPlinear, hKernel, hProject, hSquareCross⟩ :=
    NativeNormalHeatKernelEmbedding.the_same_projected_physical_operator_transports_the_normal_coefficients
      (n+n) hn O hO Ac Bc hAc hBc G H hG hH hHG Ω hΩ F hF hFmap hYmap hV Linv hI hIL hIR
  have hy₀Y : y₀ ∈ Y := Metric.mem_ball_self hR
  obtain ⟨e₀, he₀⟩ := (hCaps y₀ hy₀Y).1
  let Wbase (q : S4) :=
    -((2 * Real.sinc (InnerProductGeometry.angle (p y₀ : E5) (q : E5)))⁻¹) •
      S4NativeProjectedConnection.tangentProjection q (p y₀ : E5)
  obtain ⟨Nbase, hNbase, _hNbase0, _hMeasure, _hASm, _hA0, _hAlaw, hRec⟩ :=
    S4PhysicalGaussianHeatCoefficientRecurrence.actual_volume_normalized_radial_heat_coefficients
      (p y₀) e₀ r hr hrHalf
  have hBase : Nbase = fun x : E4 => N (x,y₀) := by
    funext x
    apply Subtype.ext
    exact (hNbase x).trans (by rw [he₀ x]; exact (hN (x,y₀)).symm)
  have hDivBase (z : Z) (hz : z ∈ Ω) :
      S4RoundWeightedDivergence.roundDivergence Wbase (Nbase z.1) - 2 = δ z.1 := by
    have h : S4RoundWeightedDivergence.roundDivergence Wbase (N (z.1,y₀)) = 2 + δ z.1 :=
      (hCaps y₀ hy₀Y).2.2.2.2.2.2 z.1 hz.1
    rw [hBase]
    change S4RoundWeightedDivergence.roundDivergence Wbase (N (z.1,y₀)) - 2 = δ z.1
    rw [h]
    ring
  let T := radialOperator Γ δ
  obtain ⟨Rpar, U, hRpar, hRpar0, hRparLaw, hUSm, hU0, hUSucc, hUdiag, hT0raw, hTsuccRaw⟩ :=
    hRec 8 (by decide) Y hY Γ hΓ hSkew Pnorm hPnorm
  have hT0 (z : Z) (hz : z ∈ Ω) : T (U 0) z = 0 := by
    have h := hT0raw z hz
    change fderiv ℝ (U 0) z (z.1, (0 : E4)) + radialReadout Γ z * U 0 z +
      (S4RoundWeightedDivergence.roundDivergence Wbase (Nbase z.1) - 2) • U 0 z = 0 at h
    rw [hDivBase z hz] at h
    exact h
  have hTSucc (j : ℕ) (z : Z) (hz : z ∈ Ω) :
      T (U (j+1)) z + ((j+1 : ℕ) : ℝ) • U (j+1) z = -Pnorm (U j) z := by
    have h := hTsuccRaw j z hz
    change (fderiv ℝ (U (j+1)) z (z.1, (0 : E4)) + radialReadout Γ z * U (j+1) z +
      (S4RoundWeightedDivergence.roundDivergence Wbase (Nbase z.1) - 2) • U (j+1) z) +
        ((j+1 : ℕ) : ℝ) • U (j+1) z = -Pnorm (U j) z at h
    rw [hDivBase z hz] at h
    exact h
  run_tac do liftM (recordBoundary "SAME_B655_SQUARE_AND_B651_COEFFICIENTS")
  have hCrossCaps (y : E4) (hy : y ∈ Y) :
      let cap := {q : S4 | InnerProductGeometry.angle (p y : E5) (q : E5) < r}
      (∃ e : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p y : E5))ᗮ,
        ∀ x : E4, ((e x : (ℝ ∙ (p y : E5))ᗮ) : E5) = normRead y x) ∧
      cap ⊆ Set.range p ∧ p ⁻¹' cap ⊆ O :=
    ⟨(hCaps y hy).1, (hCaps y hy).2.2.1, (hCaps y hy).2.2.2.1⟩
  have hCross :=
    S4PhysicalGaussianCrossTerm.actual_projected_gaussian_cross_term_is_the_same_radial_transport
      E A hA hC hMetric n a b c Ac Bc hAcValue hBcValue G H
      r hr hrHalf Y hY N hN hV hVcap hCrossCaps hSlice Linv Γ hI hIL hIR hΓRadial
      (fun Q hQ f w hw v => (hSquareCross Q hQ f w hw v).2)
  run_tac do liftM (recordBoundary "SAME_ACTUAL_B665_CROSS_AND_B655_PROJECTION")
  have hSquare (Q : Z → M₈) (hQ : ContDiffOn ℝ ∞ Q Ω) (w : Z) (hw : w ∈ V) (v : Famb) :
      Dp (Dp (fun x : E4 => kernel Q (x,w.2) v)) w.1 = kernel (Pnorm Q) w v :=
    (hSquareCross Q hQ (fun _ => 0) w hw v).1
  have hProjected (j : ℕ) (w : Z) (hw : w ∈ V) (v : Famb) :
      P (p w.1) (kernel (U j) w v) = kernel (U j) w v ∧
        kernel (U j) w (P (p w.2) v) = kernel (U j) w v := by
    rw [← hGH w.1 (hVfst hw), ← hGH w.2 (hVsnd hw)]
    exact hProject (U j) w hw v
  have hUdiag' (y : E4) (hy : y ∈ Y) : kernel (U 0) (y,y) = P (p y) := by
    apply ContinuousLinearMap.ext
    intro v
    change G y (Xi.symm (U 0 (Linv (y,y)) (Xi (H y v)))) = P (p y) v
    rw [(hDiag y hy).2.2, (hUdiag y hy).1]
    change G y (Xi.symm (Xi (H y v))) = P (p y) v
    rw [Xi.symm_apply_apply]
    exact congrArg (fun L : Famb →L[ℂ] Famb => L v) (hGH y (hYO hy))
  have hRlaw (z : Z) (hz : z ∈ Ω) :
      (Rpar z).adjoint * Rpar z = (1 : M₈) ∧ Rpar z * (Rpar z).adjoint = (1 : M₈) ∧
        fderiv ℝ Rpar z (z.1, (0 : E4)) = -(radialReadout Γ z * Rpar z) :=
    ⟨(hRparLaw z hz).2.1, (hRparLaw z hz).2.2, (hRparLaw z hz).1⟩
  refine ⟨Linv, Γ, Pnorm, Rpar, U, hI, hIL, hIR, hΓ, hSkew, hΓValue, hPnorm, hRpar,
    hRlaw, hRpar0, hUSm, hU0, hUSucc, hT0, hTSucc, ?_, hUdiag', hProjected, hSquare, ?_⟩
  · intro j
    exact ⟨hKernel (U j) (hUSm j), hKernel (Pnorm (U j)) (hPnorm (U j) (hUSm j))⟩
  intro k t ht w hw v series dt heat heatSlice
  let y : E4 := w.2
  have hwcap : w ∈ {u : Z | u.2 ∈ Y ∧ InnerProductGeometry.angle (p u.2 : E5) (p u.1 : E5) < r} :=
    hVcap ▸ hw
  have hy : y ∈ Y := hwcap.1
  let cap : Set S4 := {q : S4 | InnerProductGeometry.angle (p y : E5) (q : E5) < r}
  have hxcap : w.1 ∈ p ⁻¹' cap := hwcap.2
  obtain ⟨⟨ey, _hey⟩, _hNImage, hCapRange, _hCapO, _hFImage, _hCapMeas, _hDiv⟩ := hCaps y hy
  let Ucap := p ⁻¹' cap
  have hIntoV : MapsTo (fun x : E4 => (x,y)) Ucap V := by
    intro x hx
    change (x,y) ∈ V
    rw [hVcap]
    exact ⟨hy,hx⟩
  let columns (j : ℕ) (x : E4) : Famb := kernel (U j) (x,y) v
  let value (w' : Z) : M₈ →L[ℝ] Famb :=
    ((G w'.1).comp (XiI.comp (evalRank (Xi (H w'.2 v))))).restrictScalars ℝ
  have hValue (Q : Z → M₈) (w' : Z) : kernel Q w' v = value w' (Q (Linv w')) := rfl
  have hColumnsSm (j : ℕ) (_ : j ≤ k) : ContDiffOn ℝ ∞ (columns j) Ucap := by
    let Ev : (Famb →L[ℂ] Famb) →L[ℝ] Famb :=
      (ContinuousLinearMap.apply ℂ Famb (E := Famb) v).restrictScalars ℝ
    exact Ev.contDiff.comp_contDiffOn
      (smooth_on_left_slice y (hKernel (U j) (hUSm j)) hIntoV)
  have hColumnsProj (j : ℕ) (_ : j ≤ k) (x : E4) (hx : x ∈ Ucap) :
      P (p x) (columns j x) = columns j x :=
    (hProjected j (x,y) (hIntoV hx) v).1
  obtain ⟨hTime, hResidual⟩ :=
    gaussian_at_same_cap_center E n IP IM JP JM XiAmb P hJP hJM hP hIPSm hIMSm hJPSm hJMSm
      a b c Ac Bc G H hAc hBc hAcValue hG hH hGValue hHValue (p y) ey r hr hrHalf hCapRange
      w.1 ⟨hVfst hw,hxcap⟩ k columns hColumnsSm hColumnsProj t ht
  run_tac do liftM (recordBoundary "B648_FINITE_COLUMNS_SPECIALIZED")
  have hTimeExact : HasDerivAt (fun s : ℝ => heat s w) dt t := hTime
  refine ⟨hTimeExact, ?_⟩
  let Q : Z → M₈ := fun a => ∑ j ∈ Finset.range (k+1), t ^ j • U j a
  let Sc (x : E4) : Famb := ∑ j ∈ Finset.range (k+1), t ^ j • columns j x
  let St : Famb := ∑ j ∈ Finset.range (k+1), ((j : ℝ) * t ^ (j-1)) • kernel (U j) w v
  let phase (x : E4) : ℝ := φ (x,y)
  have hQ : ContDiffOn ℝ ∞ Q Ω :=
    ContDiffOn.sum (fun j _ => (hUSm j).const_smul (t ^ j))
  have hSc : Sc = fun x : E4 => kernel Q (x,y) v := by
    funext x
    change (∑ j ∈ Finset.range (k+1), t ^ j • kernel (U j) (x,y) v) = kernel Q (x,y) v
    simp only [hValue, Q, map_sum, map_smul]
  have hBefore : dt + Dp (Dp heatSlice) w.1 =
      gauss t w • (St + Dp (Dp Sc) w.1 -
        t⁻¹ • ((2 : ℝ) • Sc w.1 +
          (Kp phase w.1 (Dp Sc w.1) + Dp (fun x => Kp phase x (Sc x)) w.1))) :=
    hResidual
  run_tac do liftM (recordBoundary "SAME_B648_FINITE_GAUSSIAN_BEFORE_TELESCOPE")
  have hz : Linv w ∈ Ω := (hIR w hw).1
  have hFinite : St + kernel (Pnorm Q) w v + t⁻¹ • kernel (T Q) w v =
      t ^ k • kernel (Pnorm (U k)) w v := by
    simp only [St, hValue]
    exact finite_evaluated_recurrence (Ω := Ω) (z := Linv w) Pnorm T
      (fun f g hf hg α β => hPlinear f g hf hg α β (Linv w) hz)
      (fun f g hf hg α β => radialOperator_linear hΩ Γ δ f g hf hg α β hz)
      U hUSm (value w) k ht.ne' (hT0 (Linv w) hz) (fun j => hTSucc j (Linv w) hz)
  run_tac do liftM (recordBoundary "FINITE_RECURRENCE_EVALUATED_BEFORE_KERNEL_ASSEMBLY")
  exact combine_gaussian_residual (fun f => Dp (Dp f) w.1)
    (fun f => (2 : ℝ) • f w.1 +
      (Kp phase w.1 (Dp f w.1) + Dp (fun x => Kp phase x (f x)) w.1))
    hBefore hSc (hSquare Q hQ w hw v) (hCross Q hQ w hw v) hFinite


run_cmd recordBoundary "SEALED_ORIGINAL_PARAMETRIX_BODY_KERNEL_COMPLETE"

set_option linter.unusedVariables false in
theorem actual_round_joint_gaussian_parametrix_has_the_exact_finite_projected_residual :
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let VP := TwistedPlus E;
    let VM := TwistedMinus E;
    ∀ n : ℕ,
      let Camb := EuclideanSpace ℂ (Fin n);
      let Famb := EuclideanSpace ℂ (Fin (n+n));
      ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] Camb) (IM : (p : S4) → VM p →ₗᵢ[ℂ] Camb)
        (JP : (p : S4) → Camb →ₗ[ℂ] VP p) (JM : (p : S4) → Camb →ₗ[ℂ] VM p)
        (XiAmb : WithLp 2 (Camb × Camb) ≃ₗᵢ[ℂ] Famb) (P : S4 → Famb →L[ℂ] Famb),
        (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
        (∀ p (y z : Camb), P p (XiAmb (WithLp.toLp 2 (y,z))) =
          XiAmb (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
    ∀ (a b : S4) (c : Bool),
    let Uplus := S4LocalTwistedCharts.plusBase E a b
    let Uminus := S4LocalTwistedCharts.minusBase E a b
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let cm := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let coordP := fun (q : S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Y i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Y i x))
    let invP := fun (q : S4) (v : C) => ∑ j : B, v j • cp j q
    let invM := fun (q : S4) (v : C) => ∑ j : B, v j • cm j q
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) → (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x))))) →
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) →
      ∀ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ H O →
      (∀ x ∈ O, ∀ u : Pair, H x (G x u) = u) →
      (∀ x ∈ O, (G x).comp (H x) = P (p x)) →
      (∀ x ∈ O, ∀ z w : C, G x (WithLp.toLp 2 (z,w)) =
        XiAmb (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) →
      (∀ x ∈ O, ∀ z w : Camb, H x (XiAmb (WithLp.toLp 2 (z,w))) =
        WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) →
      let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
      let Dloc := fun (f : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (act true (fun y => (WithLp.ofLp (f y)).2) x,
           act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
      let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
      let F₈ := EuclideanSpace ℂ (Fin 8)
      let M₈ := F₈ →L[ℂ] F₈
      let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
        (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)))
      let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
        (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx)
      let Xiₗ := Xi.toContinuousLinearEquiv.toContinuousLinearMap
      let Xiᵢ := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let Z := E4 × E4
      let normRead := fun (y x : E4) => (conformalFactor y)⁻¹ • ambientDerivative c y x
      let normalValue := fun (z : Z) =>
        Real.cos ‖z.1‖ • (p z.2 : E5) + Real.sinc ‖z.1‖ • normRead z.2 z.1
      let physicalRead := fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q
        else RoundS4CyclicGeometry.chartZeroOPH q
      let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
      let aVol := fun x : E4 => (Real.sqrt (J x))⁻¹
      let δ := fun x : E4 => (2 * J x)⁻¹ * fderiv ℝ J x x
      let φ := fun (w : Z) => (InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5)) ^ 2 / 4
      let gauss := fun (t : ℝ) (w : Z) =>
        ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ w) / t)
      ∀ y₀ ∈ O,
        ∃ (r R : ℝ) (N : Z → S4),
          0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
          (∀ z : Z, (N z : E5) = normalValue z) ∧
          let Ba := Metric.ball (0 : E4) r
          let Y := Metric.ball y₀ R
          let Ω := Ba ×ˢ Y
          let F := fun z : Z => physicalRead (N z)
          let S := fun z : Z => (F z, z.2)
          let V := S '' Ω
          IsOpen V ∧ ContDiffOn ℝ ∞ F Ω ∧
          V = {w : Z | w.2 ∈ Y ∧ InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5) < r} ∧
          (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ p (F z) = N z ∧ φ (S z) = ‖z.1‖ ^ 2 / 4) ∧
          (∀ y ∈ Y, S (0, y) = (y, y)) ∧
          ∃ (Linv : Z → Z) (Γ : Fin 4 → Z → M₈) (Pnorm : (Z → M₈) → Z → M₈)
            (Rpar : Z → M₈) (U : ℕ → Z → M₈),
            ContDiffOn ℝ ∞ Linv V ∧
            (∀ z ∈ Ω, Linv (S z) = z) ∧
            (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) ∧
            (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) ∧
            (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) ∧
            (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : Pair,
              let v := WithLp.ofLp u
              let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4))
              Γ i z (Xi u) = Xi (WithLp.toLp 2
                (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
                 ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z))))) ∧
            (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ (Pnorm Q) Ω) ∧
            ContDiffOn ℝ ∞ Rpar Ω ∧
            (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧
              Rpar z * (Rpar z).adjoint = (1 : M₈) ∧
              fderiv ℝ Rpar z (z.1, (0 : E4)) =
                -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) ∧
            (∀ y ∈ Y, Rpar (0, y) = (1 : M₈)) ∧
            (∀ j, ContDiffOn ℝ ∞ (U j) Ω) ∧
            (∀ z : Z, U 0 z = aVol z.1 • Rpar z) ∧
            (∀ (j : ℕ) (z : Z),
              U (j + 1) z = aVol z.1 • (Rpar z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
                ((Rpar (s • z.1, z.2)).adjoint *
                  (((aVol (s • z.1))⁻¹ : ℝ) • Pnorm (U j) (s • z.1, z.2)))))) ∧
            let T := fun (Q : Z → M₈) (z : Z) =>
              fderiv ℝ Q z (z.1, (0 : E4)) +
                (∑ i : Fin 4, z.1 i • Γ i z) * Q z + δ z.1 • Q z
            (∀ z ∈ Ω, T (U 0) z = 0) ∧
            (∀ (j : ℕ) z, z ∈ Ω →
              T (U (j + 1)) z + ((j + 1 : ℕ) : ℝ) • U (j + 1) z = -Pnorm (U j) z) ∧
            let kernel := fun (Q : Z → M₈) (w : Z) =>
              (G w.1).comp (Xiᵢ.comp ((Q (Linv w)).comp (Xiₗ.comp (H w.2))))
            (∀ j, ContDiffOn ℝ ∞ (kernel (U j)) V ∧
              ContDiffOn ℝ ∞ (kernel (Pnorm (U j))) V) ∧
            (∀ y ∈ Y, kernel (U 0) (y, y) = P (p y)) ∧
            (∀ (j : ℕ) (w : Z), w ∈ V → ∀ v : Famb,
              P (p w.1) (kernel (U j) w v) = kernel (U j) w v ∧
              kernel (U j) w (P (p w.2) v) = kernel (U j) w v) ∧
            (∀ (Q : Z → M₈), ContDiffOn ℝ ∞ Q Ω → ∀ w ∈ V, ∀ v : Famb,
              let column := fun x : E4 => kernel Q (x, w.2) v
              Dp (Dp column) w.1 = kernel (Pnorm Q) w v) ∧
            ∀ (k : ℕ) (t : ℝ), 0 < t → ∀ w ∈ V, ∀ v : Famb,
              let series := fun (s : ℝ) (w' : Z) =>
                ∑ j ∈ Finset.range (k + 1), (s ^ j) • kernel (U j) w' v
              let dt := (gauss t w) •
                (((-2) / t + φ w / t ^ 2) • series t w +
                  ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • kernel (U j) w v)
              let heat := fun (s : ℝ) (w' : Z) => gauss s w' • series s w'
              let slice := fun x : E4 => heat t (x, w.2)
              HasDerivAt (fun s : ℝ => heat s w) dt t ∧
              dt + Dp (Dp slice) w.1 = (gauss t w * t ^ k) • kernel (Pnorm (U k)) w v := @proveExactParametrix.{u}

run_cmd recordBoundary "ORIGINAL_LITERAL_PUBLIC_WRAPPER_KERNEL_COMPLETE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualJointGaussianParametrix
