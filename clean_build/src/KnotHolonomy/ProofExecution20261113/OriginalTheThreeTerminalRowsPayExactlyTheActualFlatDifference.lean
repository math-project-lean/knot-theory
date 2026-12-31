import KnotHolonomy.ProofExecution20261113.OriginalTheSameTerminalRestrictionPaysExactlyTheThreeSpatialRows
import KnotHolonomy.ProofExecution20261113.OriginalEndMatrixPreservesBothTheBracketAndTheRealThreeRowPairing
import KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open scoped EuclideanSpace
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalTheSameTerminalRestrictionPaysExactlyTheThreeSpatialRows
open SU2HilbertTrace
open private pair_rows from
  KnotHolonomy.ProofExecution20261113.OriginalEndMatrixPreservesBothTheBracketAndTheRealThreeRowPairing
open private traceRows_sub from
  KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalTheThreeTerminalRowsPayExactlyTheActualFlatDifference

universe u

private theorem colorFrob (z : HilbertSU2) :
    (∑ i : Fin 2, ∑ j : Fin 2, ‖toMatrix z i j‖ ^ 2) = 2 * ‖z‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  (simp [Fin.sum_univ_two, toMatrix_apply, coordinateMatrix]; ring)

private theorem traceDifference
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hη : ∀ k : HilbertSU2, ‖ψ (toMatrix k)‖ = ‖k‖)
    (X Z : Fin 3 → Matrix2)
    (c : Fin 3 → HilbertSU2)
    (hc : ∀ i, toMatrix (c i) = X i - Z i) :
    ‖traceRows X - traceRows Z‖ ^ 2 =
      ∑ i, ‖ψ (X i) - ψ (Z i)‖ ^ 2 := by
  have he : traceRows X - traceRows Z = traceRows (fun i => toMatrix (c i)) := by
    rw [traceRows_sub X Z]
    exact congrArg traceRows (funext fun i => (hc i).symm)
  have hp := pair_rows toMatrix colorFrob c c
  simp only [real_inner_self_eq_norm_sq] at hp
  rw [he, hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hη (c i), hc i, map_sub]

private theorem zeroAndThree
    (w : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))
    (hw : w 0 = 0)
    (d : Fin 3 → Quaternion ℝ)
    (hs : ∀ i, ‖w i.succ‖ = ‖d i‖) :
    ‖w‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, hw, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a : ℝ => a ^ 2) (hs i)

theorem the_three_terminal_rows_pay_exactly_the_actual_flat_difference :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    ∀ α : CobordismPerturbations.ConnectionCore S,
    let U := α.val.val
    let Γ := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j y => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 y (v y j)))
    let _B₀ := fun i y => η (b₀ i y)
    ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2,
    (∀ h, ρ (η h) = SU2HilbertTrace.toMatrix h) →
    (∀ h, ‖η h‖ = ‖h‖) →
    ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
      (CobordismPerturbations.coreConnection S α),
    ∀ (b : ℝ) (hb : 2 < b),
    let hr : 1 < (r b).val :=
      (lt_trans (by norm_num : (1 : ℝ) < 2) hb).trans_le (le_max_right 1 b)
    let _Z := R₁.connection e (r b) hr
    ∀ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
      (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
    KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ Γ = A₀.val →
    let h := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g₀
    let F := ℝ × Model 3
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    ∀ g : F → SU2,
    ContDiffOn ℝ ∞ (fun z => (g z).val) (Ioo 2 (b + 1) ×ˢ range σ) →
    (∀ y, g (b, σ y) = h.val y) →
    let G' := fun z => ψ (g z).val
    ∀ L : Fin 4 → F → Quaternion ℝ,
    (∀ t y j, L j (t, σ y) = X U (t, y) j) →
    let b₄ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 p.2 (v p.2 j)))
    let B' := fun i p => η (b₄ i p)
    let D₀ : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    let R (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun j =>
        fderiv ℝ G' (ξ p) (D₀ j p.2) + B' j p * G' (ξ p) -
          G' (ξ p) * (B' j p + L j (ξ p)))
    let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) hb
    ∀ y : Y, R (b, y) 0 = 0 →
      ‖R (b, y)‖ ^ 2 =
        ‖formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y -
          formRows ν A₀.val y‖ ^ 2 := by
  intro K disk ν omega S hGeom hν e ψ hψ
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement G
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let η := ψ.comp SU2HilbertTrace.toMatrix
  let Y := EndBase K e
  let r (t : ℝ) : Completion.PositiveTime :=
    ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
  let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
    actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
  let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
      PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
    WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
  refine fun α => ?_
  let U := α.val.val
  let Γ := S.boundary e
  let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
  let b₀ : Fin 4 → Y → SU2HilbertTrace.HilbertSU2 :=
    Fin.cons (fun _ => 0) (fun j y => SU2HilbertTrace.toActual.symm
      (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 y (v y j)))
  let B₀ := fun i y => η (b₀ i y)
  refine fun ρ hρ hη R₁ b hb => ?_
  intro hr Z A₀ g₀ ha h F σ g hg he G' L hL b₄ B' D₀ ξ R hb₁ y hzero
  let X₁ := fun i : Fin 3 => Z.val y (v y i)
  let X₀ := fun i : Fin 3 => A₀.val.val y (v y i)
  let δ := fun i => ψ (X₁ i) - ψ (X₀ i)
  have hs (i : Fin 3) : ‖R (b, y) i.succ‖ = ‖δ i‖ := by
    let u : F := ((0 : ℝ), mfderiv (𝓡 3) (𝓡 3) σ y (v y i))
    let q := G' (b, σ y)
    have hi : ‖fderiv ℝ G' (b, σ y) u + B₀ i.succ y * q -
        q * (B₀ i.succ y + L i.succ (b, σ y))‖ = ‖δ i‖ :=
      (the_same_terminal_restriction_pays_exactly_the_three_spatial_rows
      S hGeom hν e ψ hψ α ρ hρ R₁ b hb A₀ g₀ ha g hg he L hL y i).2
    change ‖fderiv ℝ G' (b, σ y) (D₀ i.succ y) +
      B' i.succ (b, y) * G' (b, σ y) -
      G' (b, σ y) * (B' i.succ (b, y) + L i.succ (b, σ y))‖ = ‖δ i‖
    simpa only [D₀, B', b₄, B₀, b₀, Fin.cons_succ, u, q] using hi
  let c₁ := fun i : Fin 3 => toActual.symm
    (GaugeGeometry.tangentFormToSU2 (𝓡 3) Z.val Z.property.1 y (v y i))
  let c₀ := fun i : Fin 3 => toActual.symm
    (GaugeGeometry.tangentFormToSU2 (𝓡 3) A₀.val.val A₀.val.property.1 y (v y i))
  have hc₁ (i : Fin 3) : toMatrix (c₁ i) = X₁ i := by
    simp only [c₁, X₁, toMatrix_symm, GaugeGeometry.tangentFormToSU2_coe]
  have hc₀ (i : Fin 3) : toMatrix (c₀ i) = X₀ i := by
    simp only [c₀, X₀, toMatrix_symm, GaugeGeometry.tangentFormToSU2_coe]
  let c := fun i => c₁ i - c₀ i
  have hc (i : Fin 3) : toMatrix (c i) = X₁ i - X₀ i := by
    rw [show c i = c₁ i - c₀ i from rfl, map_sub, hc₁, hc₀]
  have hrows : ‖formRows ν Z y - formRows ν A₀.val y‖ ^ 2 =
      ∑ i, ‖δ i‖ ^ 2 :=
    traceDifference ψ hη X₁ X₀ c hc
  have htime : r b = (⟨b, zero_lt_one.trans hb₁⟩ : Completion.PositiveTime) :=
    Subtype.ext (max_eq_right hb₁.le)
  have hsame (t t' : Completion.PositiveTime) (ht : 1 < t.val) (ht' : 1 < t'.val)
      (heq : t = t') : R₁.connection e t ht = R₁.connection e t' ht' := by
    subst t'
    rfl
  have hZ : Z = R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁ :=
    hsame _ _ hr hb₁ htime
  rw [← hZ]
  exact (zeroAndThree (R (b, y)) hzero δ hs).trans hrows.symm

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    ∀ α : CobordismPerturbations.ConnectionCore S,
    let U := α.val.val
    let Γ := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j y => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 y (v y j)))
    let _B₀ := fun i y => η (b₀ i y)
    ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2,
    (∀ h, ρ (η h) = SU2HilbertTrace.toMatrix h) →
    (∀ h, ‖η h‖ = ‖h‖) →
    ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
      (CobordismPerturbations.coreConnection S α),
    ∀ (b : ℝ) (hb : 2 < b),
    let hr : 1 < (r b).val :=
      (lt_trans (by norm_num : (1 : ℝ) < 2) hb).trans_le (le_max_right 1 b)
    let _Z := R₁.connection e (r b) hr
    ∀ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
      (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
    KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ Γ = A₀.val →
    let h := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g₀
    let F := ℝ × Model 3
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    ∀ g : F → SU2,
    ContDiffOn ℝ ∞ (fun z => (g z).val) (Ioo 2 (b + 1) ×ˢ range σ) →
    (∀ y, g (b, σ y) = h.val y) →
    let G' := fun z => ψ (g z).val
    ∀ L : Fin 4 → F → Quaternion ℝ,
    (∀ t y j, L j (t, σ y) = X U (t, y) j) →
    let b₄ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 p.2 (v p.2 j)))
    let B' := fun i p => η (b₄ i p)
    let D₀ : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    let R (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun j =>
        fderiv ℝ G' (ξ p) (D₀ j p.2) + B' j p * G' (ξ p) -
          G' (ξ p) * (B' j p + L j (ξ p)))
    let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) hb
    ∀ y : Y, R (b, y) 0 = 0 →
      ‖R (b, y)‖ ^ 2 =
        ‖formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y -
          formRows ν A₀.val y‖ ^ 2 := the_three_terminal_rows_pay_exactly_the_actual_flat_difference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheThreeTerminalRowsPayExactlyTheActualFlatDifference
