import KnotHolonomy.ProofExecution20261113.OriginalFundamentalUnitaryColumnsGiveItsDeterminantOneFrame
import KnotHolonomy.ProofExecution20261113.OriginalOffAxisOrbitHasItsDisjointSaturatedChartBalls
import KnotHolonomy.ProofExecution20261113.OriginalFreeOrbitFrameHasTheSamePrescribedDeckMatrix
import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisPointHasItsActualSaturatedRadialFrame
import KnotHolonomy.ProofExecution20261113.OriginalNativeFrameCoverHasItsActualKillingCocycle
import KnotHolonomy.ProofExecution20261113.OriginalTubeCoversTheFixedAxisWithItsExactRetraction
import KnotHolonomy.ProofExecution20261113.OriginalRadialFramesSupplyTheExactCoarsePhaseWitness

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalLiftSuppliesTheWholePhysicalKillingAtlas

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B889:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a3af47c84137_B889_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B889" then
    IO.FS.withFile "B889_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev S := S4StereographicMetric.S4
private abbrev F := ASDSectors.SU2Model
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Axis := ↥RoundS4CyclicGeometry.axis
private abbrev axis := RoundS4CyclicGeometry.axis
private abbrev Vec (p : S) := TangentSpace (𝓡 4) p
private abbrev Sect (E : ASDSectors.NativeSU2Bundle.{u} S) := (p : S) → E.Fiber p
private abbrev Frame (E : ASDSectors.NativeSU2Bundle.{u} S) := Fin 2 → Sect E
private abbrev Connection (E : ASDSectors.NativeSU2Bundle.{u} S) :=
  CovariantDerivative (𝓡 4) F E.Fiber

private def emb (y : E2) : E4 := !₂[y 0, y 1, 0, 0]
private def base (x : E4) : E2 := !₂[x 0, x 1]
private def scale (t : ℝ) (x : E4) : E4 := !₂[x 0, x 1, t * x 2, t * x 3]
private def radial (x : E4) : E4 := !₂[0, 0, x 2, x 3]

private def normal (z : ℝ × ℝ) : E5 :=
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) + z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5)
private def normalRead (p : S) : ℝ × ℝ := ((p : E5) 3, (p : E5) 4)
private def basePart (p : S) : E5 := (p : E5) - normal (normalRead p)
private def tubeSet : Set S := {p | basePart p ≠ 0}
private def radius (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
private def domain (ε : ℝ) : Set E4 := {x | radius (x 2, x 3) < ε}
private def z4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private def power (ν : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
private def quotientCoord (ν : ℕ) (x : E4) : E4 :=
  !₂[x 0, x 1, (power ν (z4 x)).re, (power ν (z4 x)).im]
private def chart (tube : Axis × (ℝ × ℝ) → S) (axisChart : Bool → E2 → Axis)
    (c : Bool) (x : E4) : S := tube (axisChart c (base x), (x 2, x 3))

private def angle (ν : ℕ) : ℝ := 2 * Real.pi / (ν : ℝ)
private abbrev sphere (ν : ℕ) := RoundS4CyclicGeometry.sphereRotate (angle ν)
private abbrev rotate (ν : ℕ) := RoundS4CyclicGeometry.normalRotate (angle ν)
private def sector (ν : ℕ) (j : Fin ν) : S → S :=
  RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * angle ν)
private def next (ν : ℕ) (hν : 1 < ν) (j : Fin ν) : Fin ν :=
  ⟨(j.val + 1) % ν, Nat.mod_lt _ (lt_trans Nat.zero_lt_one hν)⟩
private def phaseMatrix (ν ell : ℕ) : K :=
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))
  Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell]

private def smooth {E : ASDSectors.NativeSU2Bundle.{u} S} (s : Sect E) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s p))
private def smoothOn {E : ASDSectors.NativeSU2Bundle.{u} S} (U : Set S) (s : Frame E) : Prop :=
  ∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s i p)) U
private def unitaryOn {E : ASDSectors.NativeSU2Bundle.{u} S} (U : Set S) (s : Frame E) : Prop :=
  ∀ p ∈ U, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z

private def gamma {E : ASDSectors.NativeSU2Bundle.{u} S} (A : Connection E)
    (s : Frame E) (p : S) (v : Vec p) : K :=
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v))
private def push (N : E4 → S) (x v : E4) : Vec (N x) :=
  mfderiv 𝓘(ℝ,E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
private def frameChange {E : ASDSectors.NativeSU2Bundle.{u} S} (t s : Frame E) (p : S) : K :=
  Matrix.of (fun a b : Fin 2 => inner ℂ (t a p) (s b p))
private def deck {E : ASDSectors.NativeSU2Bundle.{u} S} (ν : ℕ)
    (L : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (sphere ν p)) (s : Frame E) (p : S) : K :=
  Matrix.of (fun a b : Fin 2 => inner ℂ (s a (sphere ν p)) (L p (s b p)))

private def saturated (q : ContinuousMap S S) (U : Set S) : Prop :=
  ∀ x ∈ U, ∀ y : S, q x = q y → y ∈ U
private def radialStable (W : Set E4) : Prop :=
  ∀ x ∈ W, ∀ t ∈ Set.Icc (0 : ℝ) 1, scale t x ∈ W
private def onAxisData {E : ASDSectors.NativeSU2Bundle.{u} S} (A : Connection E)
    (ν : ℕ) (N : Bool → E4 → S) (D : Set E4) (i : S) (U : Set S) (s : Frame E) : Prop :=
  ∃ (c : Bool) (y₀ : E2) (r : ℝ), N c (emb y₀) = i ∧ 0 < r ∧ r < Real.pi / 2 ∧
    let W := Metric.ball (emb y₀) r
    U = N c '' W ∧ W ⊆ D ∧ MapsTo (rotate ν) W W ∧ radialStable W ∧
      ∀ x ∈ W, gamma A s (N c x) (push (N c) x (radial x)) = 0

private structure Patch (E : ASDSectors.NativeSU2Bundle.{u} S) (A : Connection E)
    (ν ell : ℕ) (lift : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (sphere ν p))
    (q : ContinuousMap S S) (N : Bool → E4 → S) (D : Set E4) (i : S) where
  region : Set S
  frame : Frame E
  isOpen_region : IsOpen region
  center : i ∈ region
  saturation : saturated q region
  smooth_frame : smoothOn region frame
  unitary_frame : unitaryOn region frame
  deck_value : ∀ p ∈ region, deck ν lift frame p = phaseMatrix ν ell
  axis_data : i ∈ axis → onAxisData A ν N D i region frame
  off_axis : i ∉ axis → region ⊆ axisᶜ

private theorem sector_one (ν : ℕ) (hν : 1 < ν) (p : S) :
    sector ν ⟨1,hν⟩ p = sphere ν p := by
  change RoundS4CyclicGeometry.sphereRotate (((1 : ℕ) : ℝ) * angle ν) p = sphere ν p
  rw [Nat.cast_one, one_mul]

private theorem sector_successor (ν : ℕ) (hν : 1 < ν) (j : Fin ν) (p : S) :
    sector ν ⟨1,hν⟩ (sector ν j p) = sector ν (next ν hν j) p := by
  have hStep : sector ν ⟨1,hν⟩ (sector ν j p) =
      RoundS4CyclicGeometry.sphereRotate (((j.val + 1 : ℕ) : ℝ) * angle ν) p := by
    rw [sector_one]
    change RoundS4CyclicGeometry.sphereRotate (angle ν)
      (RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * angle ν) p) = _
    rw [RoundS4CyclicGeometry.sphereRotate_add]
    congr 1
    push_cast
    ring
  by_cases h : j.val + 1 < ν
  · simpa only [sector,next,Nat.mod_eq_of_lt h] using hStep
  · have he : j.val + 1 = ν := by omega
    have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (show ν ≠ 0 by omega)
    have hPeriod : (ν : ℝ) * angle ν = 2 * Real.pi := by
      unfold angle
      field_simp [hn]
    rw [hStep, he, hPeriod]
    change RoundS4CyclicGeometry.sphereRotate (2 * Real.pi) p =
      RoundS4CyclicGeometry.sphereRotate (((j.val + 1) % ν : ℕ) * angle ν) p
    rw [he, Nat.mod_self, Nat.cast_zero, zero_mul]
    simpa only [zero_add] using RoundS4CyclicGeometry.sphereRotate_period 0 p

private theorem cast_of_heq (E : ASDSectors.NativeSU2Bundle.{u} S)
    {p q : S} (e : p = q) {v : E.Fiber p} {w : E.Fiber q} (hw : HEq v w) :
    cast (congrArg E.Fiber e) v = w :=
  eq_of_heq ((cast_heq _ _).trans hw)

private theorem inner_of_heq (E : ASDSectors.NativeSU2Bundle.{u} S)
    {p q : S} (e : p = q) (s : Sect E) {v : E.Fiber p} {w : E.Fiber q} (hw : HEq v w) :
    inner ℂ (s p) v = inner ℂ (s q) w := by
  cases e
  rw [eq_of_heq hw]

private theorem scale_zero (x : E4) : scale 0 x = emb (base x) := by
  ext i
  fin_cases i <;> simp [scale, emb, base]

private theorem base_emb (y : E2) : base (emb y) = y := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

private theorem basePart_of_three {p q : S}
    (h₀ : (q : E5) 0 = (p : E5) 0) (h₁ : (q : E5) 1 = (p : E5) 1)
    (h₂ : (q : E5) 2 = (p : E5) 2) : basePart q = basePart p := by
  ext i
  fin_cases i <;>
    simp [basePart, normal, normalRead, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      h₀, h₁, h₂]
  
run_cmd recordBoundary "ORIGINAL_CHART_MODELS_SAME_SECTOR_WRAP_AND_FIBRE_COMPARISON"

private theorem free_patch (E : ASDSectors.NativeSU2Bundle.{u} S) (A : Connection E)
    (ν ell : ℕ) (hν : 1 < ν) (hPos : 0 < 2 * ell) (hLt : 2 * ell < ν)
    (lift : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (sphere ν p))
    (L : (j : Fin ν) → (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (sector ν j p))
    (hDetL : ∀ j p (v w : E.Fiber p), E.determinant (sector ν j p) ![L j p v, L j p w] =
      E.determinant p ![v, w])
    (hSmoothL : ∀ j (σ : Sect E), smooth σ → ∃ σj : Sect E, smooth σj ∧ ∀ p, σj (sector ν j p) = L j p (σ p))
    (hOne : ∀ p (v : E.Fiber p), HEq (L ⟨1,hν⟩ p v) (lift p v))
    (hStep : ∀ j p (v : E.Fiber p), HEq (L ⟨1,hν⟩ (sector ν j p) (L j p v)) (L (next ν hν j) p v))
    (q : ContinuousMap S S)
    (hFiber : ∀ x y : S, q x = q y ↔ ∃ k : ℕ, k < ν ∧
      y = RoundS4CyclicGeometry.sphereRotate ((k : ℝ) * angle ν) x)
    (N : Bool → E4 → S) (D : Set E4) (i : S) (hi : i ∉ axis) :
    Nonempty (Patch E A ν ell lift q N D i) := by
  let e := S4LocalTwistedCharts.fundamentalChart E i
  let f₀ := S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E i
  let f : Frame E := fun a p =>
    if a = 0 then f₀ a p else (E.determinant p ![f₀ 0 p, f₀ 1 p])⁻¹ • f₀ a p
  have hFund :=
    OriginalFundamentalUnitaryColumnsGiveItsDeterminantOneFrame.the_original_fundamental_unitary_columns_give_its_determinant_one_frame E i
  obtain ⟨r, _hr, hB, _hBall, hDisj, _hR, _hCompose, hOpen, hCenter, hOff, hSat⟩ :=
    OriginalOffAxisOrbitHasItsDisjointSaturatedChartBalls.the_original_off_axis_orbit_has_its_disjoint_saturated_chart_balls
      ν hν q hFiber i e.baseSet hi hFund.1 hFund.2.1
  let B : Set S := Metric.ball i r
  let V : Set S := ⋃ j : Fin ν, sector ν j '' B
  have hSmoothB : smoothOn B f :=
    fun a => (hFund.2.2.2.1 a).mono (fun _ hx => (hB hx).1)
  have hUnitB : unitaryOn B f := fun p hp => (hFund.2.2.2.2 p (hB hp).1).2
  have hLiftStep (j : Fin ν) (p : S) (v : E.Fiber p) :
      cast (congrArg E.Fiber (sector_successor ν hν j p))
        (L ⟨1,hν⟩ (sector ν j p) (L j p v)) = L (next ν hν j) p v :=
    cast_of_heq E (sector_successor ν hν j p) (hStep j p v)
  obtain ⟨s, hs, hUnit, _hVal, hDeck⟩ :=
    OriginalFreeOrbitFrameHasTheSamePrescribedDeckMatrix.the_original_free_orbit_frame_has_the_same_prescribed_deck_matrix
      E ν ell hν hPos hLt L hDetL hSmoothL (sector_successor ν hν) hLiftStep
      B f Metric.isOpen_ball hSmoothB hUnitB hDisj
  refine ⟨⟨V, s, hOpen, hCenter, hSat, hs, hUnit, ?_, fun h => (hi h).elim, fun _ => hOff⟩⟩
  intro p hp
  have hMatrix :
      Matrix.of (fun a b : Fin 2 => inner ℂ (s a (sector ν ⟨1,hν⟩ p)) (L ⟨1,hν⟩ p (s b p))) =
        deck ν lift s p := by
    apply Matrix.ext
    intro a b
    exact inner_of_heq E (sector_one ν hν p) (s a) (hOne p (s b p))
  exact hMatrix.symm.trans (hDeck p hp).2

run_cmd recordBoundary "ACTUAL_B880_B881_B882_FREE_ORBIT_PATCH_WITH_THE_SAME_LIFT"

private def coarsePhase (q : ContinuousMap S S) (hT : IsOpen tubeSet)
    (retract : (⟨tubeSet,hT⟩ : TopologicalSpace.Opens S) → S)
    (N : E4 → S) (P : S → E4) (O : Set E4) (g : S → K) (y : S) : Prop :=
  ∃ (W Z : Set S) (hW : W ⊆ tubeSet) (φ : Fin 2 → S → ℂ),
    IsOpen W ∧ y ∈ W ∧ W ⊆ q '' (N '' O) ∧ IsOpen Z ∧
    (∀ (p : S) (hp : p ∈ W), retract ⟨p,hW hp⟩ ∈ Z) ∧
    (∀ a : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (φ a) Z) ∧
    (∀ a p, φ a p = g (N (emb (base (P p)))) a a) ∧
    ∀ x ∈ N '' O, q x ∈ W → ∃ hx : x ∈ tubeSet,
      g x = Matrix.diagonal (fun a => φ a (retract ⟨x,hx⟩))

private theorem radial_transport_eq_on_overlap (q : ContinuousMap S S) (hT : IsOpen tubeSet)
    (retract : (⟨tubeSet,hT⟩ : TopologicalSpace.Opens S) → S)
    (N : E4 → S) (P : S → E4) (O : Set E4) (g : S → K)
    (hStable : radialStable O) (hInv : ∀ x ∈ O, P (N x) = x)
    (hRet : ∀ x ∈ O, ∃ hx : N x ∈ tubeSet, retract ⟨N x,hx⟩ = N (emb (base x)))
    (hAx : ∀ b : E2, N (emb b) ∈ axis) (hFix : ∀ p ∈ axis, q p = p)
    (hPhase : ∀ y ∈ q '' (N '' O), coarsePhase q hT retract N P O g y)
    (x : S) (hx : x ∈ N '' O) : ∃ h : x ∈ tubeSet,
      let y := retract ⟨x,h⟩
      y ∈ N '' O ∧ g x = g y ∧ g y 0 1 = 0 ∧ g y 1 0 = 0 := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hz0 : emb (base z) ∈ O := by
    rw [← scale_zero]
    exact hStable z hz 0 ⟨le_rfl, zero_le_one⟩
  have hp : N z ∈ N '' O := ⟨z,hz,rfl⟩
  obtain ⟨hTz, hAxis⟩ := hRet z hz
  let p := retract ⟨N z,hTz⟩
  have hpEmb : p = N (emb (base z)) := hAxis
  have hpIn : p ∈ N '' O := ⟨emb (base z), hz0, hpEmb.symm⟩
  have hpAxis : p ∈ axis := hpEmb.symm ▸ hAx (base z)
  have hqp : q p = p := hFix p hpAxis
  obtain ⟨W, Z, hW, φ, _hWO, hQW, _hWsub, _hZO, _hφMap, _hφSm, hFormula, hAt⟩ :=
    hPhase (q (N z)) ⟨N z,hp,rfl⟩
  obtain ⟨hTz', hAtz⟩ := hAt (N z) hp hQW
  have hφ (a : Fin 2) : φ a p = g p a a := by
    rw [hFormula a p, hpEmb, hInv _ hz0, base_emb]
  have hDiag : g (N z) = Matrix.diagonal (fun a => g p a a) := by
    change g (N z) = Matrix.diagonal (fun a => φ a p) at hAtz
    rw [hAtz]
    exact congrArg Matrix.diagonal (funext hφ)
  have hpq : p ∈ q '' (N '' O) := ⟨p,hpIn,hqp⟩
  obtain ⟨W', Z', hW', φ', _hWo', hIn', _hSub', _hZo', _hMap', _hSm', _hFor', hAt'⟩ :=
    hPhase p hpq
  obtain ⟨hTp, hgp⟩ := hAt' p hpIn (hqp.symm ▸ hIn')
  have h01 : g p 0 1 = 0 := by rw [hgp]; exact Matrix.diagonal_apply_ne _ (by decide)
  have h10 : g p 1 0 = 0 := by rw [hgp]; exact Matrix.diagonal_apply_ne _ (by decide)
  have hDiagp : Matrix.diagonal (fun a => g p a a) = g p := by
    rw [hgp]
    simp only [Matrix.diagonal_apply_eq]
  exact ⟨hTz, hpIn, hDiag.trans hDiagp, h01, h10⟩

run_cmd recordBoundary "SAME_B888_PHASE_YIELDS_AXIS_PULLBACK_AND_DIAGONAL_VALUE"


theorem the_original_lift_supplies_the_whole_physical_killing_atlas :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (_hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞),
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let Sect := (p : S) → E.Fiber p;
let Smooth := fun (s : Sect) =>
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s p));
(∀ (f : S → ℂ) (s : Sect), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f → Smooth s →
    ∀ (p : S) (v : Vec p),
      A (fun q => f q • s q) p v = f p • A s p v + (mvfderiv (𝓡 4) f p v) • s p) →
(∀ s t : Sect, Smooth s → Smooth t → ∀ (p : S) (v : Vec p),
    mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
      inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)) →
(∀ s t : Sect, Smooth s → Smooth t → ∀ (p : S) (v : Vec p),
    mvfderiv (𝓡 4) (fun q => E.determinant q ![s q, t q]) p v =
      E.determinant p ![A s p v, t p] + E.determinant p ![s p, A t p v]) →
∀ (ν ell : ℕ) (hPos : 0 < 2 * ell) (hLt : 2 * ell < ν),
let θ := 2 * Real.pi / (ν : ℝ);
let R := RoundS4CyclicGeometry.sphereRotate θ;
let rotate := RoundS4CyclicGeometry.normalRotate θ;
∀ (lift : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
(∀ (p : S) (v w : E.Fiber p), E.determinant (R p) ![lift p v, lift p w] =
    E.determinant p ![v, w]) →
(∀ σ : Sect, Smooth σ → ∃ τ : Sect, Smooth τ ∧
    (∀ p : S, τ (R p) = lift p (σ p)) ∧
    ∀ (p : S) (v : Vec p),
      A τ (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = lift p (A σ p v)) →
let Γ := fun (s : Fin 2 → Sect) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let push := fun (N : E4 → S) (x v : E4) =>
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
let E2 := EuclideanSpace ℝ (Fin 2);
let Axis := ↥RoundS4CyclicGeometry.axis;
let τ : K := Matrix.diagonal ![(Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))) ^ (-(ell : ℤ)),
  (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))) ^ ell];
let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
let radial := fun x : E4 => (!₂[0,0,x 2,x 3] : E4);
let scale := fun (t : ℝ) (x : E4) => (!₂[x 0,x 1,t * x 2,t * x 3] : E4);
let d : (p : Axis) → E.Fiber (p : S) ≃ₗᵢ[ℂ] E.Fiber (p : S) := fun p =>
  Eq.mp (congrArg (fun q : S => E.Fiber (p : S) ≃ₗᵢ[ℂ] E.Fiber q)
    (RoundS4CyclicGeometry.axis_fixed θ (p : S) p.property)) (lift (p : S));
(∀ p : Axis, ∃ e : Module.Basis (Fin 2) ℂ (E.Fiber (p : S)),
  d p (e 0) = Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) • e 0 ∧
  d p (e 1) = Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) • e 1) →
let E5 := S4StereographicMetric.E5;
let normalRead := fun p : S => ((p : E5) 3,(p : E5) 4);
let radius := fun z : ℝ × ℝ => Real.sqrt (z.1^2 + z.2^2);
let normal := fun (z : ℝ × ℝ) =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) + z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let basePart := fun (p : S) => (p : E5) - normal (normalRead p);
let T : Set S := {p | basePart p ≠ 0};
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let power := fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n;
let Q := fun x : E4 => (!₂[x 0,x 1,(power ν (z4 x)).re,(power ν (z4 x)).im] : E4);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let Sector := fun (j : Fin ν) => RoundS4CyclicGeometry.sphereRotate ((j.val : ℝ) * θ);
let one : Fin ν := ⟨1, by omega⟩;
let next := fun (j : Fin ν) => (⟨(j.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ : Fin ν);
∀ (L : (j : Fin ν) → (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Sector j p)),
  (∀ j p (v w : E.Fiber p), E.determinant (Sector j p) ![L j p v, L j p w] = E.determinant p ![v,w]) →
  (∀ j (σ : Sect), Smooth σ → ∃ σj : Sect, Smooth σj ∧ ∀ p, σj (Sector j p) = L j p (σ p)) →
  (∀ p (v : E.Fiber p), HEq (L one p v) (lift p v)) →
  (∀ j p (v : E.Fiber p), HEq (L one (Sector j p) (L j p v)) (L (next j) p v)) →
  ∃ (q : ContinuousMap S S) (hT : IsOpen T),
    let Tube : TopologicalSpace.Opens S := ⟨T,hT⟩;
    ∃ (axisProj : Tube → S) (tube : Axis × (ℝ × ℝ) → S) (axisChart : Bool → E2 → Axis)
      (P : Bool → S → E4) (ε : ℝ) (U : S → Set S) (s : S → Fin 2 → Sect),
      let N := fun (c : Bool) (x : E4) => tube (axisChart c (base x),(x 2,x 3));
      let D : Set E4 := {x | radius (x 2,x 3) < ε};
      let g := fun (i j p : S) => Matrix.of (fun a b : Fin 2 => inner ℂ (s j a p) (s i b p));
      0 < ε ∧ ε < Real.pi / 2 ∧ IsOpen D ∧
      IsOpenMap q ∧ Surjective q ∧
      (∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
        (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = power ν (z5 (p : E5))) ∧
      (∀ p : S, p ∈ RoundS4CyclicGeometry.axis → q p = p) ∧
      (∀ x y : S, q x = q y ↔ ∃ j : ℕ, j < ν ∧
        y = RoundS4CyclicGeometry.sphereRotate ((j : ℝ) * θ) x) ∧
      ContMDiff (𝓡 4) (𝓡 4) ∞ axisProj ∧
      (∀ p : Tube, axisProj p ∈ RoundS4CyclicGeometry.axis ∧
        (axisProj p : E5) = ‖basePart p.val‖⁻¹ • basePart p.val) ∧
      (∀ (p : S) (hp : p ∈ T), ∃ hq : q p ∈ T, axisProj ⟨q p,hq⟩ = axisProj ⟨p,hp⟩) ∧
      (∀ (y : Axis) (z : ℝ × ℝ), (tube (y,z) : E5) = Real.cos (radius z) • ((y : S) : E5) +
        Real.sinc (radius z) • normal z) ∧
      (∀ c y, (axisChart c y : S) = S4StereographicMetric.sphereMap c (emb y)) ∧
      (∀ c : Bool, ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ (N c) ∧ IsOpen (N c '' D) ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ (P c) (N c '' D) ∧
        (∀ x ∈ D, P c (N c x) = x ∧ Q x ∈ D ∧ q (N c x) = N c (Q x) ∧
          R (N c x) = N c (rotate x) ∧ ∃ hx : N c x ∈ T,
            axisProj ⟨N c x,hx⟩ = N c (emb (base x))) ∧
        (∀ p ∈ N c '' D, P c p ∈ D ∧ N c (P c p) = p)) ∧
      (∀ i : S, IsOpen (U i) ∧ i ∈ U i ∧
        (∀ x ∈ U i, ∀ y : S, q x = q y → y ∈ U i) ∧
        (∀ a : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
          (fun p => Bundle.TotalSpace.mk' F p (s i a p)) (U i)) ∧
        (∀ p ∈ U i, Orthonormal ℂ (fun a : Fin 2 => s i a p) ∧
          E.determinant p (fun a : Fin 2 => s i a p) = 1 ∧
          ∀ z : E.Fiber p, (∑ a : Fin 2, inner ℂ (s i a p) z • s i a p) = z) ∧
        (∀ p ∈ U i, Matrix.of (fun a b : Fin 2 => inner ℂ (s i a (R p)) (lift p (s i b p))) = τ)) ∧
      (∀ i ∈ RoundS4CyclicGeometry.axis, ∃ (c : Bool) (y₀ : E2) (r : ℝ),
        N c (emb y₀) = i ∧ 0 < r ∧ r < Real.pi / 2 ∧
        let W := Metric.ball (emb y₀) r;
        U i = N c '' W ∧ W ⊆ D ∧ MapsTo rotate W W ∧
        (∀ x ∈ W, ∀ t ∈ Set.Icc (0 : ℝ) 1, scale t x ∈ W) ∧
        ∀ x ∈ W, Γ (s i) (N c x) (push (N c) x (radial x)) = 0) ∧
      (∀ i ∉ RoundS4CyclicGeometry.axis, U i ⊆ RoundS4CyclicGeometry.axisᶜ) ∧
      (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => g i j p a b) (U i ∩ U j)) ∧
      (∀ i j p, p ∈ U i ∩ U j → g i j p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ i p, p ∈ U i → g i i p = 1) ∧
      (∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k → g j k p * g i j p = g i k p) ∧
      (∀ i j p, p ∈ U i ∩ U j → ∀ j₀ : ℕ, j₀ < ν →
        g i j (RoundS4CyclicGeometry.sphereRotate ((j₀ : ℝ) * θ) p) =
          τ ^ j₀ * g i j p * (τ ^ j₀).conjTranspose) ∧
      (∀ i j (y : S), y ∈ (q '' U i) ∩ (q '' U j) → y ∈ RoundS4CyclicGeometry.axis →
        ∃ (W Z : Set S) (hW : W ⊆ T) (φ : Fin 2 → S → ℂ),
          IsOpen W ∧ y ∈ W ∧ IsOpen Z ∧
          (∀ (p : S) (hp : p ∈ W), axisProj ⟨p,hW hp⟩ ∈ Z) ∧
          (∀ a : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (φ a) Z) ∧
          ∀ x ∈ U i ∩ U j, q x ∈ W → ∃ hx : x ∈ T,
            g i j x = Matrix.diagonal (fun a => φ a (axisProj ⟨x,hx⟩))) ∧
      ∀ i j, i ∈ RoundS4CyclicGeometry.axis → j ∈ RoundS4CyclicGeometry.axis →
        ∀ x ∈ U i ∩ U j, ∃ hx : x ∈ T,
          let y := axisProj ⟨x,hx⟩;
          y ∈ U i ∩ U j ∧ g i j x = g i j y ∧ g i j y 0 1 = 0 ∧ g i j y 1 0 = 0 := by
  intro E A hA S₀ F₀ E4₀ K₀ Vec₀ Sect₀ Smooth₀ hC hHerm hDet ν ell hPos hLt θ R rotate₀
    lift hLiftDet hTransport Γ push₀ E2₀ Axis₀ τ emb₀ radial₀ scale₀ d hSpec E5₀ normalRead₀ radius₀
    normal₀ basePart₀ T z5 z4₀ power₀ Q base₀ Sector one next₀ L hLDet hLSmooth hLOne hLStep
  have hν : 1 < ν := by omega
  obtain ⟨hTau, q, hT, retract, tube, axisChart, hOpenQ, hSurj, hQVals, hQFix, hFiber,
    hretractSmooth, hretractVals, hTubeVals, hAxisChartVals, hNSmooth, hAction, hGeometry⟩ :=
    OriginalTubeCoversTheFixedAxisWithItsExactRetraction.the_original_tube_covers_the_fixed_axis_with_its_exact_retraction
      ν ell hPos hLt
  let ε : ℝ := Real.pi / 4
  have hε : 0 < ε := div_pos Real.pi_pos (by norm_num)
  have hεhalf : ε < Real.pi / 2 := by
    dsimp [ε]
    linarith [Real.pi_pos]
  obtain ⟨hD, _hUnion, hCenters, hAlong, hQin, P, hCoordinates, _hOverlap, hSmaller⟩ :=
    hGeometry ε hε hεhalf
  let N : Bool → E4 → S := chart tube axisChart
  let D : Set E4 := domain ε
  have hOpenN (c : Bool) : IsOpen (N c '' D) := (hCoordinates c).1
  have hSmoothP (c : Bool) : ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ (P c) (N c '' D) := (hCoordinates c).2.1
  have hLeft (c : Bool) (x : E4) (hx : x ∈ D) : P c (N c x) = x := ((hCoordinates c).2.2.1 x hx).1
  have hRight (c : Bool) (p : S) (hp : p ∈ N c '' D) : P c p ∈ D ∧ N c (P c p) = p :=
    (hCoordinates c).2.2.2.1 p hp
  have hRetract (c : Bool) (x : E4) (hx : x ∈ D) :
      ∃ hp : N c x ∈ tubeSet, retract ⟨N c x,hp⟩ = N c (emb (base x)) := by
    obtain ⟨hp, _, h⟩ := ((hCoordinates c).2.2.1 x hx).2
    exact ⟨hp,h⟩
  have hActs (c : Bool) (x : E4) (hx : x ∈ D) :
      q (N c x) = N c (quotientCoord ν x) ∧ sphere ν (N c x) = N c (rotate ν x) := by
    have hRadius : radius (x 2,x 3) < Real.pi / 2 := (show radius (x 2,x 3) < ε from hx).trans hεhalf
    have h := hAction c x hRadius
    exact ⟨h.1,h.2 (angle ν)⟩
  have hPreservesRetraction (p : S) (hp : p ∈ tubeSet) :
      ∃ hq : q p ∈ tubeSet, retract ⟨q p,hq⟩ = retract ⟨p,hp⟩ := by
    obtain ⟨h0,h1,h2,_⟩ := hQVals p
    have hb : basePart (q p) = basePart p := basePart_of_three h0 h1 h2
    have hq : q p ∈ tubeSet := by
      change basePart (q p) ≠ 0
      rw [hb]
      exact hp
    refine ⟨hq, Subtype.ext ?_⟩
    have hQ := (hretractVals ⟨q p,hq⟩).2
    have hP := (hretractVals ⟨p,hp⟩).2
    change (retract ⟨q p,hq⟩ : E5) = ‖basePart (q p)‖⁻¹ • basePart (q p) at hQ
    change (retract ⟨p,hp⟩ : E5) = ‖basePart p‖⁻¹ • basePart p at hP
    rw [hQ,hP,hb]
  run_tac liftM (recordBoundary "SAME_B887_TUBE_QUOTIENT_COORDINATES_AND_RETRACTION")
  have hPatches (i : S) : Nonempty (Patch E A ν ell lift q N D i) := by
    by_cases hi : i ∈ axis
    · obtain ⟨c,y₀,hy₀,hCenter⟩ := hCenters i hi
      have hSource :=
        OriginalFixedAxisPointHasItsActualSaturatedRadialFrame.the_original_fixed_axis_point_has_its_actual_saturated_radial_frame
          E A hA hC hHerm hDet ν ell hPos hLt lift hLiftDet hTransport hSpec q hFiber
          (N c) (P c) D (hNSmooth c) hD (hOpenN c) (hSmoothP c) (hLeft c) (hRight c)
          (fun x hx => (hActs c x hx).2) (fun y _ => hAlong c y) y₀ hy₀
      obtain ⟨r,s₀,hr,hrHalf,hWD,hOpen,hMem,hScale,hRotate,hSat,hSmooth,hUnit,hDeck,hRadial⟩ :=
        hSource
      let W := Metric.ball (emb y₀) r
      have hiN : i ∈ N c '' W := hCenter ▸ hMem
      exact ⟨⟨N c '' W,s₀,hOpen,hiN,hSat,hSmooth,hUnit,hDeck,
        (fun _ => ⟨c,y₀,r,hCenter,hr,hrHalf,rfl,hWD,hRotate,hScale,hRadial⟩),
        (fun h => (h hi).elim)⟩⟩
    · exact free_patch E A ν ell hν hPos hLt lift L hLDet hLSmooth hLOne hLStep q hFiber N D i hi
  let p : (i : S) → Patch E A ν ell lift q N D i := fun i => Classical.choice (hPatches i)
  let U : S → Set S := fun i => (p i).region
  let s : S → Frame E := fun i => (p i).frame
  let g : S → S → S → K := fun i j => frameChange (s j) (s i)
  have hForward (i : S) : MapsTo (sphere ν) (U i) (U i) := by
    intro x hx
    refine (p i).saturation x hx (sphere ν x) ((hFiber x (sphere ν x)).mpr ?_)
    refine ⟨1,hν,?_⟩
    change sphere ν x = RoundS4CyclicGeometry.sphereRotate (((1 : ℕ) : ℝ) * angle ν) x
    rw [Nat.cast_one, one_mul]
  have hChanges :=
    OriginalNativeFrameCoverHasItsActualKillingCocycle.the_original_native_frame_cover_has_its_actual_killing_cocycle
      E A hA hC ν ell hPos hLt hTau lift S U s
      (fun i => ⟨(p i).isOpen_region,(p i).smooth_frame,(p i).unitary_frame⟩)
      hForward (fun i => (p i).deck_value)
  have hCocycleDeck (i j x : S) (hx : x ∈ U i ∩ U j) :
      g i j (sphere ν x) * phaseMatrix ν ell = phaseMatrix ν ell * g i j x :=
    hChanges.2.2.2.2.1 i j x hx
  run_tac liftM (recordBoundary "SAME_SATURATED_AXIS_AND_FREE_FRAMES_AND_ACTUAL_B886_COCYCLE")
  have hPair (i j : S) (hi : i ∈ axis) (hj : j ∈ axis) :
      (∀ y ∈ (q '' U i) ∩ (q '' U j),
        ∃ (W Z : Set S) (hW : W ⊆ tubeSet) (φ : Fin 2 → S → ℂ),
          IsOpen W ∧ y ∈ W ∧ IsOpen Z ∧
          (∀ (z : S) (hz : z ∈ W), retract ⟨z,hW hz⟩ ∈ Z) ∧
          (∀ a : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (φ a) Z) ∧
          ∀ x ∈ U i ∩ U j, q x ∈ W → ∃ hx : x ∈ tubeSet,
            g i j x = Matrix.diagonal (fun a => φ a (retract ⟨x,hx⟩))) ∧
      ∀ x ∈ U i ∩ U j, ∃ hx : x ∈ tubeSet,
        let z := retract ⟨x,hx⟩
        z ∈ U i ∩ U j ∧ g i j x = g i j z ∧ g i j z 0 1 = 0 ∧ g i j z 1 0 = 0 := by
    obtain ⟨cᵢ,yᵢ,rᵢ,_hcᵢ,_hrᵢ,_hretractᵢ,hRegionᵢ,hDᵢ,hRotateᵢ,hScaleᵢ,hRadᵢ⟩ := (p i).axis_data hi
    obtain ⟨cⱼ,yⱼ,rⱼ,_hcⱼ,_hrⱼ,_hretractⱼ,hRegionⱼ,hDⱼ,hRotateⱼ,hScaleⱼ,hRadⱼ⟩ := (p j).axis_data hj
    let Wᵢ : Set E4 := Metric.ball (emb yᵢ) rᵢ
    let Wⱼ : Set E4 := Metric.ball (emb yⱼ) rⱼ
    have hUi : U i = N cᵢ '' Wᵢ := hRegionᵢ
    have hUj : U j = N cⱼ '' Wⱼ := hRegionⱼ
    let O₀ : Set E4 := Wⱼ ∩ N cⱼ ⁻¹' (N cᵢ '' Wᵢ)
    let Φ : E4 → E4 := fun x => P cᵢ (N cⱼ x)
    obtain ⟨_hOpenJ,_hOpenI,_hSatJ,_hSatI,hImage₀,hQImage₀,hOOpen,hΦSmooth,hΦMap,_hRotO,
      _hΦRot,hΦVal⟩ :=
      hSmaller cⱼ cᵢ Wⱼ Wᵢ Metric.isOpen_ball Metric.isOpen_ball hDⱼ hDᵢ hScaleⱼ hScaleᵢ hRotateⱼ hRotateᵢ
    have hImage : N cⱼ '' O₀ = U i ∩ U j := by
      rw [hUi,hUj]
      exact hImage₀.trans (Set.inter_comm (N cⱼ '' Wⱼ) (N cᵢ '' Wᵢ))
    have hQImage : q '' (N cⱼ '' O₀) = (q '' U i) ∩ (q '' U j) := by
      rw [hUi,hUj]
      exact hQImage₀.trans (Set.inter_comm (q '' (N cⱼ '' Wⱼ)) (q '' (N cᵢ '' Wᵢ)))
    have hDO : O₀ ⊆ D := fun _ hx => hDⱼ hx.1
    have hStable : radialStable O₀ := fun x hx t ht => ((hΦVal x hx).2.2 t ht).1
    have hN₀Maps : MapsTo (N cⱼ) O₀ (U j) := by
      intro x hx
      rw [hUj]
      exact ⟨x,hx.1,rfl⟩
    have hN₁Maps : MapsTo (N cᵢ) Wᵢ (U i) := by
      intro x hx
      rw [hUi]
      exact ⟨x,hx,rfl⟩
    have hΦEq : EqOn (N cⱼ) (N cᵢ ∘ Φ) O₀ := fun x hx => (hΦVal x hx).1.symm
    have hCoarse : ∀ y ∈ q '' (N cⱼ '' O₀), coarsePhase q hT retract (N cⱼ) (P cⱼ) O₀ (g i j) y :=
      OriginalRadialFramesSupplyTheExactCoarsePhaseWitness.the_original_radial_frames_supply_the_exact_coarse_phase_witness
        E A hA hC ν ell hPos hLt q tubeSet hT retract hOpenQ
        (U j) (U i) (s j) (s i) (p j).isOpen_region (p i).isOpen_region
        (p j).smooth_frame (p i).smooth_frame (p j).unitary_frame (p i).unitary_frame
        (fun x hx => hCocycleDeck i j x ⟨hx.2,hx.1⟩)
        D O₀ Wᵢ (N cⱼ) (N cᵢ) (P cⱼ) (hOpenN cⱼ) (hSmoothP cⱼ)
        (hLeft cⱼ) (hRight cⱼ) (hRetract cⱼ)
        (fun x hx => ⟨hQin x hx,(hActs cⱼ x hx).1⟩)
        (hNSmooth cⱼ) (hNSmooth cᵢ) hOOpen Metric.isOpen_ball hDO hN₀Maps hN₁Maps
        hStable (fun x hx => (hActs cⱼ x (hDO hx)).2)
        (fun x hx => hRadⱼ x hx.1) hRadᵢ Φ hΦSmooth hΦMap hΦEq (fun x hx => (hΦVal x hx).2.1)
    constructor
    · intro y hy
      have hy' : y ∈ q '' (N cⱼ '' O₀) := hQImage.symm ▸ hy
      obtain ⟨W,Z,hW,φ,hOpenW,hWy,_hWSub,hOpenZ,hMap,hSmooth,_hφ,hValues⟩ := hCoarse y hy'
      refine ⟨W,Z,hW,φ,hOpenW,hWy,hOpenZ,hMap,hSmooth,?_⟩
      intro x hx hxW
      exact hValues x (hImage.symm ▸ hx) hxW
    · intro x hx
      obtain ⟨hxT,hy,hg,h01,h10⟩ :=
        radial_transport_eq_on_overlap q hT retract (N cⱼ) (P cⱼ) O₀ (g i j)
          hStable (fun z hz => hLeft cⱼ z (hDO hz)) (fun z hz => hRetract cⱼ z (hDO hz))
          (hAlong cⱼ) hQFix hCoarse x (hImage.symm ▸ hx)
      exact ⟨hxT,hImage ▸ hy,hg,h01,h10⟩
  run_tac liftM (recordBoundary "SAME_B887_SMALLER_OVERLAP_AND_B888_ORIENTED_COARSE_PHASE")
  have hChartValues (c : Bool) :
      ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ (N c) ∧ IsOpen (N c '' D) ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ (P c) (N c '' D) ∧
        (∀ x ∈ D, P c (N c x) = x ∧ quotientCoord ν x ∈ D ∧ q (N c x) = N c (quotientCoord ν x) ∧
          sphere ν (N c x) = N c (rotate ν x) ∧ ∃ hx : N c x ∈ tubeSet,
            retract ⟨N c x,hx⟩ = N c (emb (base x))) ∧
        (∀ p ∈ N c '' D, P c p ∈ D ∧ N c (P c p) = p) :=
    ⟨hNSmooth c,hOpenN c,hSmoothP c,
      (fun x hx => ⟨hLeft c x hx,hQin x hx,(hActs c x hx).1,(hActs c x hx).2,hRetract c x hx⟩),
      hRight c⟩
  refine ⟨q,hT,retract,tube,axisChart,P,ε,U,s,hε,hεhalf,hD,hOpenQ,hSurj,hQVals,hQFix,hFiber,
    hretractSmooth,hretractVals,hPreservesRetraction,hTubeVals,hAxisChartVals,hChartValues,
    (fun i => ⟨(p i).isOpen_region,(p i).center,(p i).saturation,(p i).smooth_frame,
      (p i).unitary_frame,(p i).deck_value⟩),
    (fun i => (p i).axis_data),(fun i => (p i).off_axis),
    hChanges.1,hChanges.2.1,hChanges.2.2.1,hChanges.2.2.2.1,hChanges.2.2.2.2.2,
    ?_,fun i j hi hj => (hPair i j hi hj).2⟩
  intro i j y hy hAxis
  have hFixed := hQFix y hAxis
  have hIn (k : S) (hk : y ∈ q '' U k) : y ∈ U k := by
    obtain ⟨x,hx,hxy⟩ := hk
    exact (p k).saturation x hx y (hxy.trans hFixed.symm)
  have hi : i ∈ axis := by
    by_contra hn
    exact ((p i).off_axis hn (hIn i hy.1)) hAxis
  have hj : j ∈ axis := by
    by_contra hn
    exact ((p j).off_axis hn (hIn j hy.2)) hAxis
  exact (hPair i j hi hj).1 y hy

run_cmd recordBoundary "EXACT_ORIGINAL_PHYSICAL_KILLING_ATLAS_CONTRACT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalLiftSuppliesTheWholePhysicalKillingAtlas
