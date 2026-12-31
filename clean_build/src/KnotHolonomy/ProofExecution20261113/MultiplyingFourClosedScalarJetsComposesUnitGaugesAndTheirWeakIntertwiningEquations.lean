import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.MultiplyingFourClosedScalarJetsComposesUnitGaugesAndTheirWeakIntertwiningEquations

universe u

private theorem weighted_products_mem {Y : Type u}
    [AddCommMonoid Y] [Module ℝ Y] (S : Submodule ℝ Y)
    (d : Fin 4 → Fin 4 → ℝ) (P : Y → Y → Y)
    (hP : ∀ q ∈ S, ∀ r ∈ S, P q r ∈ S)
    (x y : Fin 4 → Y) (hx : ∀ i, x i ∈ S) (hy : ∀ j, y j ∈ S) :
    (∑ i, ∑ j, d i j • P (x i) (y j)) ∈ S := by
  exact S.sum_mem fun i _ =>
    S.sum_mem fun j _ => S.smul_mem (d i j) (hP (x i) (hx i) (y j) (hy j))

private theorem weighted_product_snd {X H : Type u}
    [AddCommMonoid X] [Module ℝ X] [AddCommMonoid H] [Module ℝ H]
    (d : Fin 4 → Fin 4 → ℝ) (M : X × H → H → H)
    (P : X × H → X × H → X × H)
    (hP : ∀ q r, (P q r).2 = M q r.2 + M r q.2)
    (x y : Fin 4 → X × H) :
    (∑ i, ∑ j, d i j • P (x i) (y j)).2 =
      (∑ i, ∑ j, d i j • M (x i) (y j).2) +
      (∑ i, ∑ j, d j i • M (y i) (x j).2) := by
  calc
    (∑ i, ∑ j, d i j • P (x i) (y j)).2 =
        ∑ i, ∑ j, (d i j • M (x i) (y j).2 + d i j • M (y j) (x i).2) := by
      simp only [Prod.snd_sum, Prod.smul_snd, hP, smul_add]
    _ = (∑ i, ∑ j, d i j • M (x i) (y j).2) +
        (∑ i, ∑ j, d i j • M (y j) (x i).2) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by
      congr 1
      exact Finset.sum_comm

private theorem slot_zero_add_ae {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (w z : Fin 4 → Lp (PiLp 2 (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3))) 2 μ) :
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Quaternion ℝ)
    ∀ᵐ p ∂μ, ∀ i : Fin 3,
      quat (fun k => (w k + z k) p 0 i) =
        quat (fun k => w k p 0 i) + quat (fun k => z k p 0 i) := by
  intro quat
  have hAdd : ∀ᵐ p ∂μ, ∀ k : Fin 4, (w k + z k) p = w k p + z k p :=
    eventually_all.mpr fun k => Lp.coeFn_add (w k) (z k)
  filter_upwards [hAdd] with p hp
  intro i
  dsimp only [quat]
  rw [hp 0, hp 1, hp 2, hp 3]
  rfl

private theorem compose_intertwining {Q : Type u} [Ring Q] (x y a b d : Q) :
    x * (y * a - b * y) + (x * b - d * x) * y =
      (x * y) * a - d * (x * y) := by
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

theorem the_ordered_gauge_product_preserves_the_closed_unit_graph_and_composes_the_weak_equations :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let read := fun (q : Q₀) => ![q.re, q.imI, q.imJ, q.imK]
    let basis := fun (i : Fin 4) => quat (Pi.single i 1)
    let c := fun (k i j : Fin 4) => read (basis i * basis j) k
    let Y₀ := X × H
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    ∀ (S₀ : Submodule ℝ Y₀) (M : Y₀ →L[ℝ] H →L[ℝ] H)
      (P₀ : Y₀ →L[ℝ] Y₀ →L[ℝ] Y₀),
      (∀ q r, P₀ q r = (q.1 * r.1, M q r.2 + M r q.2)) →
      (∀ q ∈ S₀, ∀ r ∈ S₀, P₀ q r ∈ S₀) →
      ∀ (G : (Fin 4 → Y₀) →L[ℝ] (Fin 4 → Y₀) →L[ℝ] (Fin 4 → Y₀))
        (L R : (Fin 4 → Y₀) →L[ℝ] (Fin 4 → H) →L[ℝ] (Fin 4 → H)),
      (∀ x y k, G x y k = ∑ i, ∑ j, c k i j • P₀ (x i) (y j)) →
      (∀ x y p, val (G x y) p = val x p * val y p) →
      (∀ x y k, L x y k = ∑ i, ∑ j, c k i j • M (x i) (y j)) →
      (∀ x y k, R x y k = ∑ i, ∑ j, c k j i • M (x i) (y j)) →
      (∀ (x y : Fin 4 → Y₀), (∀ k, x k ∈ S₀) → (∀ k, y k ∈ S₀) →
        ∀ᵐ p ∂μ, ∀ i : Fin 3,
          slot (L x (fun k => (y k).2)) p 0 i = val x p * dx y p i ∧
          slot (R x (fun k => (y k).2)) p 0 i = dx y p i * val x p) →
      let unit := fun (x : Fin 4 → Y₀) => (∀ k, x k ∈ S₀) ∧
        (∀ p : ↥K, Quaternion.normSq (val x p.val) = 1)
      let fit := fun (x : Fin 4 → Y₀) (a b : Fin 3 → H) =>
        ∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p 0 j - A b p 0 j * val x p
      (∀ (x y : Fin 4 → Y₀), (∀ k, x k ∈ S₀) → (∀ k, y k ∈ S₀) →
        (∀ k, G x y k ∈ S₀) ∧
        (∀ᵐ p ∂μ, ∀ i : Fin 3, dx (G x y) p i =
          val x p * dx y p i + dx x p i * val y p)) ∧
      (∀ x y, unit x → unit y → unit (G x y)) ∧
      ∀ (x y : Fin 4 → Y₀) (a b d : Fin 3 → H),
        unit x → unit y → fit x b d → fit y a b → fit (G x y) a d := by
  intro E V B μ H K X ext Q₀ quat read basis c Y₀ val slot dx A
    S₀ M P₀ hP₀ hPClosed G L R hG hVal hL hR hSlot unit fit
  have hClosed (x y : Fin 4 → Y₀) (hx : ∀ k, x k ∈ S₀) (hy : ∀ k, y k ∈ S₀) :
      ∀ k, G x y k ∈ S₀ := by
    intro k
    rw [hG]
    exact weighted_products_mem S₀ (c k) (fun q r => P₀ q r) hPClosed x y hx hy

  have hPSecond (q r : Y₀) : (P₀ q r).2 = M q r.2 + M r q.2 :=
    congrArg Prod.snd (hP₀ q r)
  have hSecond (x y : Fin 4 → Y₀) (k : Fin 4) :
      (G x y k).2 = L x (fun j => (y j).2) k + R y (fun i => (x i).2) k := by
    calc
      (G x y k).2 = (∑ i, ∑ j, c k i j • P₀ (x i) (y j)).2 :=
        congrArg Prod.snd (hG x y k)
      _ = (∑ i, ∑ j, c k i j • M (x i) (y j).2) +
          (∑ i, ∑ j, c k j i • M (y i) (x j).2) :=
        weighted_product_snd (c k) (fun q w => M q w) (fun q r => P₀ q r)
          hPSecond x y
      _ = L x (fun j => (y j).2) k + R y (fun i => (x i).2) k := by
        rw [hL, hR]

  have hLeibniz (x y : Fin 4 → Y₀) (hx : ∀ k, x k ∈ S₀) (hy : ∀ k, y k ∈ S₀) :
      ∀ᵐ p ∂μ, ∀ i : Fin 3, dx (G x y) p i =
        val x p * dx y p i + dx x p i * val y p := by
    let l := L x (fun k => (y k).2)
    let r := R y (fun k => (x k).2)
    have hRead : (fun k => (G x y k).2) = fun k => l k + r k :=
      funext (hSecond x y)
    filter_upwards [slot_zero_add_ae μ l r, hSlot x y hx hy, hSlot y x hy hx]
      with p hAdd hLeft hRight
    intro i
    calc
      dx (G x y) p i = slot (fun k => l k + r k) p 0 i := by
        change slot (fun k => (G x y k).2) p 0 i = _
        rw [hRead]
      _ = slot l p 0 i + slot r p 0 i := hAdd i
      _ = val x p * dx y p i + dx x p i * val y p :=
        congrArg₂ (· + ·) (hLeft i).1 (hRight i).2

  refine ⟨fun x y hx hy => ⟨hClosed x y hx hy, hLeibniz x y hx hy⟩, ?_, ?_⟩
  · intro x y hx hy
    refine ⟨hClosed x y hx.1 hy.1, ?_⟩
    intro p
    rw [hVal, map_mul, hx.2 p, hy.2 p, mul_one]
  · intro x y a b d hx hy hfX hfY
    change ∀ᵐ p ∂μ, ∀ j : Fin 3,
      dx (G x y) p j = val (G x y) p * A a p 0 j - A d p 0 j * val (G x y) p
    filter_upwards [hLeibniz x y hx.1 hy.1, hfX, hfY] with p hProd hX hY
    intro j
    rw [hProd j, hX j, hY j, hVal]
    exact compose_intertwining (val x p) (val y p) (A a p 0 j) (A b p 0 j) (A d p 0 j)

end KnotHolonomy.ProofExecution20261113.MultiplyingFourClosedScalarJetsComposesUnitGaugesAndTheirWeakIntertwiningEquations
