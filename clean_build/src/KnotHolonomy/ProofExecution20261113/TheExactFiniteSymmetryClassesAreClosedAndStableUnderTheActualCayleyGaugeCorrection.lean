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

namespace KnotHolonomy.ProofExecution20261113.TheExactFiniteSymmetryClassesAreClosedAndStableUnderTheActualCayleyGaugeCorrection

universe u

private theorem regular_connections_are_determined_by_their_fields
    {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    {Z : Set (Lp (PiLp 2 (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3))) 2 μ)}
    (hFaith : ∀ z ∈ Z, ∀ w ∈ Z, (∀ᵐ p ∂μ, z p 0 = w p 0) → z = w)
    {a b : Fin 3 → Lp (PiLp 2 (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3))) 2 μ}
    (ha : ∀ i, a i ∈ Z) (hb : ∀ i, b i ∈ Z) :
    let E := EuclideanSpace ℝ (Fin 3)
    let dir := fun (z : Lp (PiLp 2 (fun _ : Fin 4 => E)) 2 μ) (p v : E) =>
      ∑ j : Fin 3, v j * z p 0 j
    let field := fun (c : Fin 3 → Lp (PiLp 2 (fun _ : Fin 4 => E)) 2 μ) (p v : E) =>
      (⟨0, dir (c 0) p v, dir (c 1) p v, dir (c 2) p v⟩ : Quaternion ℝ)
    (∀ᵐ p ∂μ, ∀ v, field a p v = field b p v) → a = b := by
  intro E dir field h
  funext i
  apply hFaith (a i) (ha i) (b i) (hb i)
  filter_upwards [h] with p hp
  apply PiLp.ext
  intro j
  let e : E := EuclideanSpace.single j 1
  have hDir (z : Lp (PiLp 2 (fun _ : Fin 4 => E)) 2 μ) :
      dir z p e = z p 0 j := by
    simp [dir, e, ite_mul]
  have he := hp e
  have h0 : a 0 p 0 j = b 0 p 0 j := by
    simpa only [field, hDir] using congrArg (fun q : Quaternion ℝ => q.imI) he
  have h1 : a 1 p 0 j = b 1 p 0 j := by
    simpa only [field, hDir] using congrArg (fun q : Quaternion ℝ => q.imJ) he
  have h2 : a 2 p 0 j = b 2 p 0 j := by
    simpa only [field, hDir] using congrArg (fun q : Quaternion ℝ => q.imK) he
  exact Fin.cases (motive := fun k : Fin 3 => a k p 0 j = b k p 0 j)
    h0 (Fin.cases h1 (Fin.cases h2 (fun i => Fin.elim0 i))) i

private theorem isClosed_regular_fixed_connections
    {H Γ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Z : Set H} (hZ : IsClosed Z) (U : Γ → (Fin 3 → H) →L[ℝ] (Fin 3 → H)) :
    IsClosed {a : Fin 3 → H | (∀ i, a i ∈ Z) ∧ ∀ γ, U γ a = a} := by
  have hReg : IsClosed {a : Fin 3 → H | ∀ i, a i ∈ Z} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i : Fin 3 => hZ.preimage (continuous_apply i)
  have hFixed : IsClosed {a : Fin 3 → H | ∀ γ, U γ a = a} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun γ => isClosed_eq (U γ).continuous continuous_id
  exact hReg.inter hFixed

private theorem unit_quaternion_conjugation_mul (τ x y : Quaternion ℝ)
    (hτ : Quaternion.normSq τ = 1) :
    star τ * (x * y) * τ = (star τ * x * τ) * (star τ * y * τ) := by
  have hInv : τ * star τ = 1 := by
    rw [Quaternion.self_mul_star, hτ, Quaternion.coe_one]
  calc
    star τ * (x * y) * τ = star τ * x * (1 * y) * τ := by simp [mul_assoc]
    _ = star τ * x * ((τ * star τ) * y) * τ := by rw [hInv]
    _ = (star τ * x * τ) * (star τ * y * τ) := by simp only [mul_assoc]

private theorem isClosed_equivariant_gauges
    {H K Γ : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {unit : (Fin 4 → C(K, ℝ) × H) → Prop} (hUnit : IsClosed {x | unit x})
    (value : (Fin 4 → C(K, ℝ) × H) → K → Quaternion ℝ)
    (hValue : ∀ x p, value x p =
      (⟨(x 0).1 p, (x 1).1 p, (x 2).1 p, (x 3).1 p⟩ : Quaternion ℝ))
    (rel : Γ → K → K → Prop) (τ : Γ → Quaternion ℝ) :
    IsClosed {x | unit x ∧ ∀ γ p q, rel γ p q →
      value x p = star (τ γ) * value x q * τ γ} := by
  have hValContinuous (p : K) : Continuous fun x : Fin 4 → C(K, ℝ) × H => value x p := by
    have hCoord (i : Fin 4) : Continuous fun x : Fin 4 → C(K, ℝ) × H => (x i).1 p :=
      (continuous_eval_const p).comp (continuous_fst.comp (continuous_apply i))
    let one : Quaternion ℝ := ⟨1, 0, 0, 0⟩
    let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let k : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    have hExpand : (fun x : Fin 4 → C(K, ℝ) × H => value x p) =
        (fun x : Fin 4 → C(K, ℝ) × H => (x 0).1 p • one + (x 1).1 p • i +
          (x 2).1 p • j + (x 3).1 p • k) := by
      funext x
      rw [hValue]
      apply Quaternion.ext <;> simp [one, i, j, k]
    rw [hExpand]
    exact ((((hCoord 0).smul continuous_const).add ((hCoord 1).smul continuous_const)).add
      ((hCoord 2).smul continuous_const)).add ((hCoord 3).smul continuous_const)
  have hEq : ∀ γ p q, IsClosed {x | value x p = star (τ γ) * value x q * τ γ} := by
    intro γ p q
    exact isClosed_eq (hValContinuous p) ((continuous_const.mul (hValContinuous q)).mul continuous_const)
  have hEquiv : IsClosed {x | ∀ γ p q, rel γ p q →
      value x p = star (τ γ) * value x q * τ γ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun γ => isClosed_iInter fun p => isClosed_iInter fun q =>
      isClosed_iInter fun _ : rel γ p q => hEq γ p q
  exact hUnit.inter hEquiv

private theorem finite_cayley_stability
    {V G K Γ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Γ]
    (π₀ : V → V) (hπZero : π₀ 0 = 0) (pot : V → K → Quaternion ℝ)
    (val : G → K → Quaternion ℝ) (reg : V → Prop)
    (fit : G → V → V → Prop) (unit : G → Prop)
    (act : G → V → V) (g : V → G) (cay : Quaternion ℝ → Quaternion ℝ)
    (hAct : ∀ x a, unit x → reg a →
      reg (act x a) ∧ fit x a (act x a) ∧ ∀ b, reg b → (fit x a b ↔ b = act x a))
    (hCay : ∀ τ : Quaternion ℝ, Quaternion.normSq τ = 1 →
      ∀ z, cay (star τ * z * τ) = star τ * cay z * τ)
    (hNear : ∀ᶠ v in 𝓝 (0 : V), unit (g v) ∧
      ∀ p, val (g v) p = cay (pot (π₀ v) p))
    (hProduct : ∀ x y, unit x → unit y →
      ∃ z, unit z ∧ (∀ p, val z p = val x p * val y p) ∧
      ∀ a, reg a → act z a = act x (act y a))
    (τ : Γ → Quaternion ℝ) (hτ : ∀ γ, Quaternion.normSq (τ γ) = 1)
    (U : Γ → V →L[ℝ] V) (rel : Γ → K → K → Prop)
    (D₀ : Set V) (hMemD : ∀ a, a ∈ D₀ ↔ reg a ∧ ∀ γ, U γ a = a) :
    let Ad := fun (γ : Γ) (q : Quaternion ℝ) => star (τ γ) * q * τ γ
    (∀ γ,
      (∀ a, reg a → reg (U γ a) ∧ π₀ (U γ a) = U γ (π₀ a)) ∧
      (∀ a, π₀ a = a → π₀ (U γ a) = U γ a ∧
        ∀ p q, rel γ p q → pot (U γ a) p = Ad γ (pot a q)) ∧
      ∀ x y, unit x → unit y →
        (∀ p q, rel γ p q → val y p = Ad γ (val x q)) →
        ∀ a b, fit x a b → fit y (U γ a) (U γ b)) →
    let G₁ := {x | unit x ∧ ∀ γ p q, rel γ p q → val x p = Ad γ (val x q)}
    g (0 : V) ∈ G₁ ∧
    (∀ x ∈ G₁, ∀ a ∈ D₀, act x a ∈ D₀) ∧
    (∀ x ∈ G₁, ∀ y ∈ G₁, ∃ z ∈ G₁, ∀ a ∈ D₀, act z a = act x (act y a)) ∧
    (∀ᶠ v in 𝓝 (0 : V), π₀ v = v → (∀ γ, U γ v = v) → g v ∈ G₁) ∧
    (∀ᶠ v in 𝓝 (0 : V), ∀ a ∈ D₀, ∀ γ,
      π₀ (act (g v) a) = 0 → π₀ v = v →
        π₀ (act (g (U γ v)) a) = 0 ∧ π₀ (U γ v) = U γ v) := by
  intro Ad hU G₁
  have hActEquiv (γ : Γ) (x y : G) (a : V)
      (hx : unit x) (hy : unit y) (ha : reg a)
      (hVal : ∀ p q : K, rel γ p q → val y p = Ad γ (val x q)) :
      U γ (act x a) = act y (U γ a) := by
    obtain ⟨hb, hFit, _⟩ := hAct x a hx ha
    have hUa := ((hU γ).1 a ha).1
    have hUb := ((hU γ).1 (act x a) hb).1
    have hFitU : fit y (U γ a) (U γ (act x a)) :=
      (hU γ).2.2 x y hx hy hVal a (act x a) hFit
    exact ((hAct y (U γ a) hy hUa).2.2 (U γ (act x a)) hUb).mp hFitU
  have hActD : ∀ x ∈ G₁, ∀ a ∈ D₀, act x a ∈ D₀ := by
    intro x hx a ha
    obtain ⟨haReg, haFixed⟩ := (hMemD a).mp ha
    have hReg := (hAct x a hx.1 haReg).1
    apply (hMemD (act x a)).mpr
    refine ⟨hReg, fun γ => ?_⟩
    calc
      U γ (act x a) = act x (U γ a) := hActEquiv γ x x a hx.1 hx.1 haReg (hx.2 γ)
      _ = act x a := congrArg (act x) (haFixed γ)
  have hProductG : ∀ x ∈ G₁, ∀ y ∈ G₁, ∃ z ∈ G₁,
      ∀ a ∈ D₀, act z a = act x (act y a) := by
    intro x hx y hy
    obtain ⟨z, hzUnit, hzVal, hzAct⟩ := hProduct x y hx.1 hy.1
    have hz : z ∈ G₁ := by
      refine ⟨hzUnit, fun γ p q hq => ?_⟩
      calc
        val z p = val x p * val y p := hzVal p
        _ = Ad γ (val x q) * Ad γ (val y q) := by
          rw [hx.2 γ p q hq, hy.2 γ p q hq]
        _ = Ad γ (val x q * val y q) :=
          (unit_quaternion_conjugation_mul (τ γ) (val x q) (val y q) (hτ γ)).symm
        _ = Ad γ (val z q) := congrArg (Ad γ) (hzVal q).symm
    exact ⟨z, hz, fun a ha => hzAct a ((hMemD a).mp ha).1⟩
  let cayleyRead := fun v : V => unit (g v) ∧
    ∀ p : K, val (g v) p = cay (pot (π₀ v) p)
  have hReadImage (γ : Γ) : ∀ᶠ v in 𝓝 (0 : V), cayleyRead (U γ v) := by
    have hCont : Tendsto (U γ) (𝓝 0) (𝓝 (U γ 0)) :=
      (U γ).continuous.continuousAt
    have hTendsto : Tendsto (U γ) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using hCont
    exact hTendsto.eventually hNear
  have hNearBoth : ∀ᶠ v in 𝓝 (0 : V), cayleyRead v ∧ ∀ γ, cayleyRead (U γ v) :=
    hNear.and (eventually_all.mpr hReadImage)
  have hCayleyEquiv (γ : Γ) (v : V) (hπ : π₀ v = v)
      (hv : cayleyRead v) (hUv : cayleyRead (U γ v)) :
      ∀ p q : K, rel γ p q → val (g (U γ v)) p = Ad γ (val (g v) q) := by
    obtain ⟨hπU, hPot⟩ := (hU γ).2.1 v hπ
    intro p q hq
    calc
      val (g (U γ v)) p = cay (pot (π₀ (U γ v)) p) := hUv.2 p
      _ = cay (pot (U γ v) p) := congrArg (fun a => cay (pot a p)) hπU
      _ = cay (Ad γ (pot v q)) := congrArg cay (hPot p q hq)
      _ = Ad γ (cay (pot v q)) := hCay (τ γ) (hτ γ) (pot v q)
      _ = Ad γ (cay (pot (π₀ v) q)) := congrArg (fun a => Ad γ (cay (pot a q))) hπ.symm
      _ = Ad γ (val (g v) q) := congrArg (Ad γ) (hv.2 q).symm
  have hCayleyG (v : V) (hv : cayleyRead v) (hπ : π₀ v = v)
      (hFixed : ∀ γ, U γ v = v) : g v ∈ G₁ := by
    refine ⟨hv.1, fun γ p q hq => ?_⟩
    have hUv : cayleyRead (U γ v) := by rwa [hFixed γ]
    have hEq := hCayleyEquiv γ v hπ hv hUv p q hq
    rwa [hFixed γ] at hEq
  have hGZero : g (0 : V) ∈ G₁ := by
    have hNearMem : {v : V | cayleyRead v} ∈ 𝓝 (0 : V) := hNear
    have h0 : (0 : V) ∈ {v : V | cayleyRead v} := mem_of_mem_nhds hNearMem
    exact hCayleyG 0 h0 hπZero (fun γ => (U γ).map_zero)
  have hGNear : ∀ᶠ v in 𝓝 (0 : V), π₀ v = v → (∀ γ, U γ v = v) → g v ∈ G₁ :=
    hNear.mono fun v hv => hCayleyG v hv
  have hRootNear : ∀ᶠ v in 𝓝 (0 : V), ∀ a ∈ D₀, ∀ γ,
      π₀ (act (g v) a) = 0 → π₀ v = v →
        π₀ (act (g (U γ v)) a) = 0 ∧ π₀ (U γ v) = U γ v := by
    filter_upwards [hNearBoth] with v hv a ha γ hRoot hπ
    obtain ⟨haReg, haFixed⟩ := (hMemD a).mp ha
    have hActionReg : reg (act (g v) a) := (hAct (g v) a hv.1.1 haReg).1
    have hEquiv := hActEquiv γ (g v) (g (U γ v)) a hv.1.1 (hv.2 γ).1 haReg
      (hCayleyEquiv γ v hπ hv.1 (hv.2 γ))
    rw [haFixed γ] at hEquiv
    refine ⟨?_, ((hU γ).2.1 v hπ).1⟩
    calc
      π₀ (act (g (U γ v)) a) = π₀ (U γ (act (g v) a)) := congrArg π₀ hEquiv.symm
      _ = U γ (π₀ (act (g v) a)) := ((hU γ).1 (act (g v) a) hActionReg).2
      _ = U γ 0 := congrArg (U γ) hRoot
      _ = 0 := (U γ).map_zero
  exact ⟨hGZero, hActD, hProductG, hGNear, hRootNear⟩

theorem the_actual_finite_isotropy_action_closes_the_two_solution_spaces_and_preserves_each_nearby_root :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    ∀ (Z₀ : Set H) (R : H →L[ℝ] H) (L : H →L[ℝ] X),
      IsClosed Z₀ → (∀ z ∈ Z₀, ∀ w ∈ Z₀, (∀ᵐ p ∂μ, z p 0 = w p 0) → z = w) →
      let dir := fun (z : H) (p v : E) => ∑ i : Fin 3, v i * z p 0 i
      let Q₀ := Quaternion ℝ
      let q₃ := fun (r : ℝ) (x : Fin 3 → ℝ) => (⟨r, x 0, x 1, x 2⟩ : Q₀)
      let V₃ := Fin 3 → H
      let field := fun (a : V₃) (p v : E) => q₃ 0 (fun i => dir (a i) p v)
      let π₀ := fun (a : V₃) (i : Fin 3) => R (a i)
      let pot := fun (a : V₃) (p : ↥K) => q₃ 0 (fun i => L (a i) p)
      let reg := fun (a : V₃) => ∀ i, a i ∈ Z₀
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
      let Y₀ := X × H
      let G₀ := Fin 4 → Y₀
      let val := fun (x : G₀) (p : E) =>
        q₃ (ext (x 0).1 p) (fun i => ext (x i.succ).1 p)
      let dx := fun (x : G₀) (p : E) (j : Fin 3) =>
        q₃ ((x 0).2 p 0 j) (fun i => (x i.succ).2 p 0 j)
      let A := fun (a : V₃) (p : E) (j : Fin 3) => q₃ 0 (fun i => a i p 0 j)
      let fit := fun (x : G₀) (a b : V₃) =>
        ∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p j - A b p j * val x p
      ∀ S₀ : Submodule ℝ Y₀,
      let unit := fun (x : G₀) => (∀ k, x k ∈ S₀) ∧
        (∀ p : ↥K, Quaternion.normSq (val x p.val) = 1)
      ∀ (act : G₀ → V₃ → V₃) (g : V₃ → G₀) (cay : Q₀ → Q₀),
        IsClosed {x | unit x} →
        (∀ x a, unit x → reg a →
          reg (act x a) ∧ fit x a (act x a) ∧ ∀ b, reg b → (fit x a b ↔ b = act x a)) →
        (∀ τ : Q₀, Quaternion.normSq τ = 1 → ∀ z, cay (star τ * z * τ) = star τ * cay z * τ) →
        (∀ᶠ v in 𝓝 (0 : V₃), unit (g v) ∧
          ∀ p : ↥K, val (g v) p.val = cay (pot (π₀ v) p)) →
        (∀ x y, unit x → unit y → ∃ z, unit z ∧ (∀ p, val z p = val x p * val y p) ∧
          ∀ a, reg a → act z a = act x (act y a)) →
        ∀ (Γ : Type) [Fintype Γ] (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → Q₀),
          (∀ γ, Quaternion.normSq (τ γ) = 1) →
          let Ad := fun (γ : Γ) (q : Q₀) => star (τ γ) * q * τ γ
          ∀ U : Γ → V₃ →L[ℝ] V₃,
          (∀ γ,
        (∀ a, reg a → reg ((U γ) a) ∧ π₀ ((U γ) a) = (U γ) (π₀ a)) ∧
        (∀ a, π₀ a = a → π₀ ((U γ) a) = (U γ) a ∧
          ∀ p q : ↥K, q.val = O γ p.val → pot ((U γ) a) p = Ad γ (pot a q)) ∧
        (∀ a, ∀ᵐ p ∂μ, ∀ v, field ((U γ) a) p v = Ad γ (field a (O γ p) (O γ v))) ∧
      ∀ (x y : G₀), (∀ k, x k ∈ S₀) → (∀ k, y k ∈ S₀) →
        (∀ p q : ↥K, q.val = O γ p.val → val y p.val = Ad γ (val x q.val)) →
        ∀ a b, fit x a b → fit y ((U γ) a) ((U γ) b)) →
          let D₀ := {a : V₃ | reg a ∧ ∀ γ, ∀ᵐ p ∂μ, ∀ v,
            field a p v = Ad γ (field a (O γ p) (O γ v))}
          let G₁ := {x : G₀ | unit x ∧ ∀ γ, ∀ p q : ↥K,
            q.val = O γ p.val → val x p.val = Ad γ (val x q.val)}
          IsClosed D₀ ∧ IsClosed G₁ ∧ g 0 ∈ G₁ ∧
          (∀ x ∈ G₁, ∀ a ∈ D₀, act x a ∈ D₀) ∧
          (∀ x ∈ G₁, ∀ y ∈ G₁, ∃ z ∈ G₁, ∀ a ∈ D₀, act z a = act x (act y a)) ∧
          (∀ᶠ v in 𝓝 (0 : V₃), π₀ v = v → (∀ γ, U γ v = v) → g v ∈ G₁) ∧
          (∀ᶠ v in 𝓝 (0 : V₃), ∀ a ∈ D₀, ∀ γ,
            π₀ (act (g v) a) = 0 → π₀ v = v →
              π₀ (act (g (U γ v)) a) = 0 ∧ π₀ (U γ v) = U γ v) := by
  intro E V B μ H K X Z₀ R L hClosed hFaith dir Q₀ q₃ V₃ field π₀ pot reg
    ext Y₀ G₀ val dx A fit S₀ unit act g cay hUnit hAct hCay hNear hProduct
    Γ instΓ O τ hτ Ad U hU D₀ G₁
  have hMemD (a : V₃) : a ∈ D₀ ↔ reg a ∧ ∀ γ, U γ a = a := by
    constructor
    · intro ha
      have haReg : reg a := ha.1
      refine ⟨haReg, fun γ => ?_⟩
      have hUaReg := ((hU γ).1 a haReg).1
      have hSame : ∀ᵐ p ∂μ, ∀ v, field (U γ a) p v = field a p v := by
        filter_upwards [(hU γ).2.2.1 a, ha.2 γ] with p hUpper hLower
        intro v
        exact (hUpper v).trans (hLower v).symm
      exact regular_connections_are_determined_by_their_fields hFaith hUaReg haReg hSame
    · rintro ⟨ha, hFixed⟩
      refine ⟨ha, fun γ => ?_⟩
      have hField := (hU γ).2.2.1 a
      rw [hFixed γ] at hField
      exact hField
  have hDClosed : IsClosed D₀ := by
    have hD : D₀ = {a : V₃ | reg a ∧ ∀ γ, U γ a = a} :=
      Set.ext hMemD
    rw [hD]
    exact isClosed_regular_fixed_connections hClosed U
  have hValOnK (x : G₀) (p : ↥K) :
      val x p.val =
        (⟨(x 0).1 p, (x 1).1 p, (x 2).1 p, (x 3).1 p⟩ : Quaternion ℝ) := by
    have hp := p.property
    simp only [val, q₃, ext, dite_eq_left hp]
    rfl
  have hGClosed : IsClosed G₁ :=
    isClosed_equivariant_gauges hUnit (fun x p => val x p.val) hValOnK
      (fun γ p q => q.val = O γ p.val) τ
  have hπZero : π₀ (0 : V₃) = 0 := by
    funext i
    exact R.map_zero
  let rel := fun (γ : Γ) (p q : ↥K) => q.val = O γ p.val
  have hProductOnK : ∀ x y, unit x → unit y →
      ∃ z, unit z ∧ (∀ p : ↥K, val z p.val = val x p.val * val y p.val) ∧
        ∀ a, reg a → act z a = act x (act y a) := by
    intro x y hx hy
    obtain ⟨z, hz, hValue, hCompose⟩ := hProduct x y hx hy
    exact ⟨z, hz, fun p => hValue p.val, hCompose⟩
  refine ⟨hDClosed, hGClosed, ?_⟩
  apply finite_cayley_stability π₀ hπZero pot (fun x p => val x p.val) reg fit unit
    act g cay hAct hCay hNear hProductOnK τ hτ U rel D₀ hMemD
  intro γ
  refine ⟨(hU γ).1, (hU γ).2.1, ?_⟩
  intro x y hx hy hValue
  exact (hU γ).2.2.2 x y hx.1 hy.1 hValue

end KnotHolonomy.ProofExecution20261113.TheExactFiniteSymmetryClassesAreClosedAndStableUnderTheActualCayleyGaugeCorrection

