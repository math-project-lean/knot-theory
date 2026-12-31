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

namespace KnotHolonomy.ProofExecution20261113.TheWeakQuaternionGaugeEquationDefinesTheSameClosedGraphAsTheGenuineBilateralAction

universe u


private theorem quaternion_normSq_of_coordinates (r : Fin 4 → ℝ) :
    Quaternion.normSq (⟨r 0, r 1, r 2, r 3⟩ : Quaternion ℝ) = ∑ i, r i ^ 2 := by
  simp only [Quaternion.normSq_def, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Fin.sum_univ_four]
  ring

private theorem isClosed_unit_coordinates {K₁ H₁ : Type*}
    [TopologicalSpace K₁] [TopologicalSpace H₁]
    (T : Set (C(K₁, ℝ) × H₁)) (hT : IsClosed T) :
    IsClosed {x : Fin 4 → C(K₁, ℝ) × H₁ |
      (∀ k, x k ∈ T) ∧ ∀ p : K₁, (∑ k, (x k).1 p ^ 2) = 1} := by
  have hRows : IsClosed (⋂ k : Fin 4,
      (fun x : Fin 4 → C(K₁, ℝ) × H₁ => x k) ⁻¹' T) :=
    isClosed_iInter fun k => hT.preimage (continuous_apply k)
  have hUnitAt (p : K₁) :
      IsClosed {x : Fin 4 → C(K₁, ℝ) × H₁ | (∑ k, (x k).1 p ^ 2) = 1} := by
    have hCoord (k : Fin 4) :
        Continuous (fun x : Fin 4 → C(K₁, ℝ) × H₁ => (x k).1 p) :=
      (continuous_eval_const p).comp (continuous_fst.comp (continuous_apply k))
    have hSum : Continuous (fun x : Fin 4 → C(K₁, ℝ) × H₁ => ∑ k, (x k).1 p ^ 2) := by
      simp only [Fin.sum_univ_four]
      exact (((hCoord 0).pow 2).add ((hCoord 1).pow 2)).add ((hCoord 2).pow 2)
        |>.add ((hCoord 3).pow 2)
    exact isClosed_eq hSum continuous_const
  have hUnit : IsClosed (⋂ p : K₁,
      {x : Fin 4 → C(K₁, ℝ) × H₁ | (∑ k, (x k).1 p ^ 2) = 1}) :=
    isClosed_iInter hUnitAt
  convert hRows.inter hUnit using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]

private theorem continuousMap_norm_le_one_of_unit_coordinates {K₁ : Type*}
    [TopologicalSpace K₁] [CompactSpace K₁] (f : Fin 4 → C(K₁, ℝ))
    (hUnit : ∀ p : K₁, (∑ k, f k p ^ 2) = 1) (k : Fin 4) : ‖f k‖ ≤ 1 := by
  apply (ContinuousMap.norm_le (f k) zero_le_one).2
  intro p
  have hk : f k p ^ 2 ≤ ∑ i, f i p ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (f i p)) (Finset.mem_univ k)
  rw [hUnit p] at hk
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (f k p - 1), sq_nonneg (f k p + 1)]

private theorem eq_of_unit_quaternion_intertwiners {q t d l r : Quaternion ℝ}
    (hq : Quaternion.normSq q = 1) (hl : d = t - l * q) (hr : d = t - r * q) :
    l = r := by
  have hqStar : q * star q = 1 := by
    rw [Quaternion.self_mul_star, hq, Quaternion.coe_one]
  have hMul : l * q = r * q := by
    calc
      l * q = t - d := by rw [hl]; abel
      _ = r * q := by rw [hr]; abel
  calc
    l = (l * q) * star q := by rw [mul_assoc, hqStar, mul_one]
    _ = (r * q) * star q := congrArg (fun z => z * star q) hMul
    _ = r := by rw [mul_assoc, hqStar, mul_one]

private theorem isClosed_regular_action_graph {U₁ G₁ : Type*}
    [TopologicalSpace U₁] [T2Space U₁] [TopologicalSpace G₁]
    (act₁ : G₁ → U₁ → U₁) (reg₁ : U₁ → Prop) (unit₁ : G₁ → Prop)
    (hAct : Continuous (fun p : G₁ × U₁ => act₁ p.1 p.2))
    (hReg : IsClosed {a | reg₁ a}) (hUnit : IsClosed {x | unit₁ x}) :
    IsClosed {p : U₁ × U₁ × G₁ |
      reg₁ p.1 ∧ reg₁ p.2.1 ∧ unit₁ p.2.2 ∧ p.2.1 = act₁ p.2.2 p.1} := by
  have ha : Continuous (fun p : U₁ × U₁ × G₁ => p.1) := continuous_fst
  have hb : Continuous (fun p : U₁ × U₁ × G₁ => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hx : Continuous (fun p : U₁ × U₁ × G₁ => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hGraph : IsClosed {p : U₁ × U₁ × G₁ | p.2.1 = act₁ p.2.2 p.1} :=
    isClosed_eq hb (hAct.comp (hx.prodMk ha))
  exact (hReg.preimage ha).inter
    ((hReg.preimage hb).inter ((hUnit.preimage hx).inter hGraph))

theorem a_weak_intertwiner_is_exactly_the_continuous_gauge_action_on_the_closed_unit_graph :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    let ext := fun (u : X) (p : E) => if h : p ∈ K then u ⟨p,h⟩ else 0
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let Y₀ := X × H
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    let curv := fun (a : Fin 3 → H) (p : E) (i j : Fin 3) =>
      A a p i.succ j - A a p j.succ i + (A a p 0 i * A a p 0 j - A a p 0 j * A a p 0 i)
    let U := Fin 3 → H
    let G₀ := Fin 4 → Y₀
    let Z₀ := closure Z
    let reg := fun (a : U) => ∀ i, a i ∈ Z₀
    ∀ (T : Set Y₀) (act : G₀ → U → U), IsClosed T →
      Continuous (fun p : G₀ × U => act p.1 p.2) →
      (∀ z ∈ Z₀, ∀ w ∈ Z₀, (∀ᵐ p ∂μ, z p 0 = w p 0) → z = w) →
      let unit := fun (x : G₀) => (∀ k, x k ∈ T) ∧
        (∀ p : ↥K, Quaternion.normSq (val x p.val) = 1)
      let fit := fun (x : G₀) (a b : U) =>
        ∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p 0 j - A b p 0 j * val x p
      (∀ x a, (∀ k, x k ∈ T) → (∀ p : ↥K, (∑ k, (x k).1 p ^ 2) = 1) → reg a →
        let b := act x a
        reg b ∧ fit x a b ∧
          (∀ᵐ p ∂μ, ∀ i j, curv b p i j = val x p * curv a p i j * star (val x p) ∧
            ‖curv b p i j‖ = ‖curv a p i j‖)) →
      Continuous (fun p : G₀ × U => act p.1 p.2) ∧
      IsClosed {x | unit x} ∧
      (∀ x, unit x ↔ (∀ k, x k ∈ T) ∧ (∀ p : ↥K, (∑ k, (x k).1 p ^ 2) = 1)) ∧
      (∀ x, unit x → ∀ k, ‖(x k).1‖ ≤ 1) ∧
      (∀ x a, unit x → reg a →
        reg (act x a) ∧ fit x a (act x a) ∧
        ∀ b, reg b → (fit x a b ↔ b = act x a)) ∧
      (∀ x a b, unit x → reg a → reg b → fit x a b →
          (∀ᵐ p ∂μ, ∀ i j, curv b p i j = val x p * curv a p i j * star (val x p) ∧
            ‖curv b p i j‖ = ‖curv a p i j‖)) ∧
      IsClosed {p : U × U × G₀ |
        reg p.1 ∧ reg p.2.1 ∧ unit p.2.2 ∧ fit p.2.2 p.1 p.2.1} := by
  intro E e V jet B μ H K X ext Z Q₀ quat Y₀ val slot dx A curv U G₀ Z₀ reg
    T act hT hAct hFaith unit fit hAction

  have hCoordinates (x : G₀) (p : ↥K) :
      Quaternion.normSq (val x p.val) = ∑ k, (x k).1 p ^ 2 := by
    have hExt (k : Fin 4) : ext (x k).1 p.val = (x k).1 p := dite_eq_left p.property
    simpa only [val, quat, hExt] using
      quaternion_normSq_of_coordinates (fun k => (x k).1 p)

  have hUnit (x : G₀) :
      unit x ↔ (∀ k, x k ∈ T) ∧ (∀ p : ↥K, (∑ k, (x k).1 p ^ 2) = 1) := by
    constructor
    · intro hx
      exact ⟨hx.1, fun p => (hCoordinates x p).symm.trans (hx.2 p)⟩
    · intro hx
      exact ⟨hx.1, fun p => (hCoordinates x p).trans (hx.2 p)⟩

  have hClosedUnit : IsClosed {x | unit x} := by
    convert isClosed_unit_coordinates T hT using 1
    ext x
    exact hUnit x

  have hBound (x : G₀) (hx : unit x) (k : Fin 4) : ‖(x k).1‖ ≤ 1 :=
    continuousMap_norm_le_one_of_unit_coordinates (fun i => (x i).1) ((hUnit x).1 hx).2 k

  have hBall : ∀ᵐ p ∂μ, p ∈ B :=
    ae_restrict_mem (μ := (volume : Measure E)) Metric.isOpen_ball.measurableSet
  have hUnitAE (x : G₀) (hx : unit x) :
      ∀ᵐ p ∂μ, Quaternion.normSq (val x p) = 1 :=
    hBall.mono fun p hp => hx.2 ⟨p, Metric.ball_subset_closedBall hp⟩

  -- The two equations agree on the value slots of the three regular jets.
  have hUnique (x : G₀) (a b c : U) (hx : unit x) (hb : reg b) (hc : reg c)
      (hxb : fit x a b) (hxc : fit x a c) : b = c := by
    funext k
    apply hFaith (b k) (hb k) (c k) (hc k)
    filter_upwards [hUnitAE x hx, hxb, hxc] with p hp hbp hcp
    apply PiLp.ext
    intro j
    have hA : A b p 0 j = A c p 0 j :=
      eq_of_unit_quaternion_intertwiners hp (hbp j) (hcp j)
    fin_cases k
    · exact congrArg (fun q : Q₀ => q.imI) hA
    · exact congrArg (fun q : Q₀ => q.imJ) hA
    · exact congrArg (fun q : Q₀ => q.imK) hA

  have hFit (x : G₀) (a : U) (hx : unit x) (ha : reg a) :
      reg (act x a) ∧ fit x a (act x a) ∧
        ∀ b, reg b → (fit x a b ↔ b = act x a) := by
    obtain ⟨hReg, hEq, _⟩ := hAction x a hx.1 ((hUnit x).1 hx).2 ha
    refine ⟨hReg, hEq, fun b hb => ⟨?_, ?_⟩⟩
    · intro hxb
      exact hUnique x a b (act x a) hx hb hReg hxb hEq
    · rintro rfl
      exact hEq

  have hCurv (x : G₀) (a b : U) (hx : unit x) (ha : reg a) (hb : reg b)
      (hf : fit x a b) :
      ∀ᵐ p ∂μ, ∀ i j, curv b p i j = val x p * curv a p i j * star (val x p) ∧
        ‖curv b p i j‖ = ‖curv a p i j‖ := by
    have heq := ((hFit x a hx ha).2.2 b hb).1 hf
    rw [heq]
    exact (hAction x a hx.1 ((hUnit x).1 hx).2 ha).2.2

  have hReg : IsClosed {a | reg a} := by
    have hEach : IsClosed (⋂ k : Fin 3, (fun a : U => a k) ⁻¹' Z₀) :=
      isClosed_iInter fun k => isClosed_closure.preimage (continuous_apply k)
    convert hEach using 1
    ext a
    simp only [reg, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]

  have hClosedFit : IsClosed {p : U × U × G₀ |
      reg p.1 ∧ reg p.2.1 ∧ unit p.2.2 ∧ fit p.2.2 p.1 p.2.1} := by
    convert isClosed_regular_action_graph act reg unit hAct hReg hClosedUnit using 1
    ext p
    change (reg p.1 ∧ reg p.2.1 ∧ unit p.2.2 ∧ fit p.2.2 p.1 p.2.1) ↔
      (reg p.1 ∧ reg p.2.1 ∧ unit p.2.2 ∧ p.2.1 = act p.2.2 p.1)
    constructor
    · rintro ⟨ha, hb, hx, hf⟩
      exact ⟨ha, hb, hx, ((hFit p.2.2 p.1 hx ha).2.2 p.2.1 hb).1 hf⟩
    · rintro ⟨ha, hb, hx, heq⟩
      exact ⟨ha, hb, hx, ((hFit p.2.2 p.1 hx ha).2.2 p.2.1 hb).2 heq⟩

  exact ⟨hAct, hClosedUnit, hUnit, hBound, hFit, hCurv, hClosedFit⟩

end KnotHolonomy.ProofExecution20261113.TheWeakQuaternionGaugeEquationDefinesTheSameClosedGraphAsTheGenuineBilateralAction
