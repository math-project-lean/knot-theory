import KnotHolonomy.ProofExecution20261113.OriginalTheInverseEndGaugeCancelsAllThreeActualBoundaryDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedEndRestrictionHasExactlyThoseThreeSpatialRows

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
open OriginalTheInverseEndGaugeCancelsAllThreeActualBoundaryDerivatives
open OriginalTheSelectedEndRestrictionHasExactlyThoseThreeSpatialRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTerminalRestrictionPaysExactlyTheThreeSpatialRows

universe u

theorem the_same_terminal_restriction_pays_exactly_the_three_spatial_rows :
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
    let B₀ := fun i y => η (b₀ i y)
    ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2,
    (∀ h, ρ (η h) = SU2HilbertTrace.toMatrix h) →
    ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
      (CobordismPerturbations.coreConnection S α),
    ∀ (b : ℝ) (hb : 2 < b),
    let hr : 1 < (r b).val :=
      (lt_trans (by norm_num : (1 : ℝ) < 2) hb).trans_le (le_max_right 1 b)
    let Z := R₁.connection e (r b) hr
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
    ∀ (y : Y) (i : Fin 3),
    let u : F := ((0 : ℝ), mfderiv (𝓡 3) (𝓡 3) σ y (v y i))
    let q := G' (b, σ y)
    let Δ := ψ (Z.val y (v y i)) - ψ (A₀.val.val y (v y i))
    let R := fderiv ℝ G' (b, σ y) u + B₀ i.succ y * q -
      q * (B₀ i.succ y + L i.succ (b, σ y))
    R = -(q * Δ) ∧ ‖R‖ = ‖Δ‖ := by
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
  refine fun ρ hρ R₁ b hb => ?_
  intro hr Z A₀ g₀ ha h F σ g hg he G' L hL y i u q Δ R
  have hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) hb
  have hz : B₀ i.succ y + X U (b, y) i.succ = ψ (Z.val y (v y i)) :=
    (the_selected_end_restriction_has_exactly_those_three_spatial_rows
      S hGeom hν e ψ hψ α ρ hρ R₁ b hb₁ y i).2
  have hB : B₀ i.succ y = ψ (Γ.val y (v y i)) := by
    have hmat : SU2HilbertTrace.toMatrix (b₀ i.succ y) = Γ.val y (v y i) := by
      simp only [b₀, Fin.cons_succ, SU2HilbertTrace.toMatrix_symm,
        GaugeGeometry.tangentFormToSU2_coe]
    exact congrArg ψ hmat
  have hc := the_inverse_end_gauge_cancels_all_three_actual_boundary_derivatives
    G e ψ hψ Γ A₀.val g₀ ha b hb g hg he y (v y i)
  have hq : ‖q‖ = 1 := hc.2.1
  have hd : fderiv ℝ G' (b, σ y) u + ψ (Γ.val y (v y i)) * q =
      q * ψ (A₀.val.val y (v y i)) := sub_eq_zero.mp hc.2.2
  have hR : R = -(q * Δ) := by
    have hrow : L i.succ (b, σ y) = X U (b, y) i.succ := hL b y i.succ
    change fderiv ℝ G' (b, σ y) u + B₀ i.succ y * q -
      q * (B₀ i.succ y + L i.succ (b, σ y)) =
      -(q * (ψ (Z.val y (v y i)) - ψ (A₀.val.val y (v y i))))
    rw [hrow, hz, hB, hd, mul_sub, neg_sub]
  exact ⟨hR, by rw [hR, norm_neg, norm_mul, hq, one_mul]⟩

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
    let B₀ := fun i y => η (b₀ i y)
    ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2,
    (∀ h, ρ (η h) = SU2HilbertTrace.toMatrix h) →
    ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
      (CobordismPerturbations.coreConnection S α),
    ∀ (b : ℝ) (hb : 2 < b),
    let hr : 1 < (r b).val :=
      (lt_trans (by norm_num : (1 : ℝ) < 2) hb).trans_le (le_max_right 1 b)
    let Z := R₁.connection e (r b) hr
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
    ∀ (y : Y) (i : Fin 3),
    let u : F := ((0 : ℝ), mfderiv (𝓡 3) (𝓡 3) σ y (v y i))
    let q := G' (b, σ y)
    let Δ := ψ (Z.val y (v y i)) - ψ (A₀.val.val y (v y i))
    let R := fderiv ℝ G' (b, σ y) u + B₀ i.succ y * q -
      q * (B₀ i.succ y + L i.succ (b, σ y))
    R = -(q * Δ) ∧ ‖R‖ = ‖Δ‖ := the_same_terminal_restriction_pays_exactly_the_three_spatial_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTerminalRestrictionPaysExactlyTheThreeSpatialRows
