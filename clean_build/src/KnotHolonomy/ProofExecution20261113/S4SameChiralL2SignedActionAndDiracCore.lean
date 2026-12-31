import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.LinearPMap

noncomputable section
open MeasureTheory Filter Bundle Function KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open scoped _root_.Topology

private def b578Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B578:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_46067f6b8219_B578_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B578" then
    IO.FS.withFile "B578_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b578Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.S4SameChiralL2SignedActionAndDiracCore

private theorem value_of_total_eq.{u,v} {B : Type u} {V : B → Type v}
    {F : Type} (t : ∀ p, V p) {p q : B} (x : V p)
    (h : Bundle.TotalSpace.mk' F q (t q) = Bundle.TotalSpace.mk' F p x) :
    t p = x := by
  have hbase : q = p := congrArg Bundle.TotalSpace.proj h
  subst q
  exact Bundle.TotalSpace.mk_injective p h

private theorem iterate_twice_of_neg.{u} {H : Type u} [AddGroup H]
    (f : H → H) (ν : ℕ) (h : ∀ x, f^[ν] x = -x) :
    f^[2 * ν] = id := by
  funext x
  simp only [two_mul, Function.iterate_add_apply, h, neg_neg, id_eq]

theorem same_native_l2_rotation_iterates_with_original_fiber_values.{u} :
let S4 := S4StereographicMetric.S4;
let F := S4LocalTwistedCharts.TensorModel;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
let μ := S4RoundVolume.roundVolume;
∀ (V : S4 → Type u) [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [TopologicalSpace (Bundle.TotalSpace F V)] (R : S4 → S4)
  (d : (p : S4) → V p ≃ₗᵢ[ℂ] V (R p)),
  let T := Bundle.TotalSpace F V;
  let lift := fun z : T => Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd);
  let Raw := S4NativeRoundL2Quotient.RoundL2Raw V;
  let se := S4NativeRoundL2Quotient.roundL2SectionSetoid V;
  let H := Quotient se;
  let q := Quotient.mk se;
  ∀ (g : NormedAddCommGroup H),
    letI : NormedAddCommGroup H := g;
    ∀ (i : InnerProductSpace ℂ H),
      letI : InnerProductSpace ℂ H := i;
      ∀ (U : H ≃ₗᵢ[ℂ] H) (ν : ℕ), 0 < ν →
        (∀ s : Raw, ∃ t : Raw, U (q s) = q t ∧ ∀ p : S4, t.1 (R p) = d p (s.1 p)) →
        (∀ s : Raw, ∃ t : Raw, q t = -(q s) ∧ ∀ᵐ p ∂μ, t.1 p = -s.1 p) →
        (∀ z : T, lift^[ν] z = Bundle.TotalSpace.mk' F z.proj (-z.snd)) →
        (∀ (n : ℕ) (s : Raw), ∃ t : Raw,
          (fun z : H => U z)^[n] (q s) = q t ∧
          ∀ p : S4, lift^[n] (Bundle.TotalSpace.mk' F p (s.1 p)) =
            Bundle.TotalSpace.mk' F (R^[n] p) (t.1 (R^[n] p))) ∧
        (∀ x : H, (fun z : H => U z)^[ν] x = -x) ∧
        (fun z : H => U z)^[2 * ν] = id
 := by
  intro S4 F μ V gV iV tt R d T lift Raw se H q g i U ν hν hStep hNeg hOrder
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℂ H := i
  let f : H → H := fun z => U z
  have hIterate (n : ℕ) (s : Raw) :
      ∃ t : Raw, f^[n] (q s) = q t ∧
        ∀ p : S4, lift^[n] (Bundle.TotalSpace.mk' F p (s.1 p)) =
          Bundle.TotalSpace.mk' F (R^[n] p) (t.1 (R^[n] p)) := by
    induction n with
    | zero => exact ⟨s, rfl, fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨t, ht, hLift⟩ := ih
      obtain ⟨w, hw, hVal⟩ := hStep t
      refine ⟨w, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', ht]
        exact hw
      · intro p
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hLift p]
        change Bundle.TotalSpace.mk' F (R (R^[n] p)) (d (R^[n] p) (t.1 (R^[n] p))) =
          Bundle.TotalSpace.mk' F (R (R^[n] p)) (w.1 (R (R^[n] p)))
        rw [hVal (R^[n] p)]
  run_tac do
    liftM (b578Boundary "ACTUAL_NATIVE_ITERATES")
  have hSign (x : H) : f^[ν] x = -x := by
    refine Quotient.inductionOn x ?_
    intro s
    obtain ⟨t, ht, hLift⟩ := hIterate ν s
    obtain ⟨w, hw, hNegValue⟩ := hNeg s
    have hPoint (p : S4) : t.1 p = -s.1 p :=
      value_of_total_eq t.1 (-s.1 p)
        ((hLift p).symm.trans (hOrder (Bundle.TotalSpace.mk' F p (s.1 p))))
    have hq : q t = q w := by
      apply Quotient.sound
      apply (S4NativeRoundL2Quotient.roundL2SectionSetoid_value V t w).2
      filter_upwards [hNegValue] with p hp
      exact (hPoint p).trans hp.symm
    exact ht.trans (hq.trans hw)
  exact ⟨hIterate, hSign, iterate_twice_of_neg f ν hSign⟩

run_cmd b578Boundary "DECLARATION_1"

theorem same_chiral_unitaries_supply_actual_block_grading_and_core.{u} :
∀ (SP SM : Type u)
  [NormedAddCommGroup SP] [InnerProductSpace ℂ SP]
  [NormedAddCommGroup SM] [InnerProductSpace ℂ SM],
  let H := WithLp 2 (SP × SM);
  ∀ (UP : SP ≃ₗᵢ[ℂ] SP) (UM : SM ≃ₗᵢ[ℂ] SM) (Γ : H ≃ₗᵢ[ℂ] H) (ν : ℕ),
    0 < ν →
    (∀ x : SP, (fun z : SP => UP z)^[ν] x = -x) →
    (∀ x : SM, (fun z : SM => UM z)^[ν] x = -x) →
    (∀ x : H, WithLp.ofLp (Γ x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)) →
    ∃ U : H ≃ₗᵢ[ℂ] H,
      (∀ x : H, WithLp.ofLp (U x) = (UP (WithLp.ofLp x).1, UM (WithLp.ofLp x).2)) ∧
      (∀ x : H, U (Γ x) = Γ (U x)) ∧
      (∀ x : H, (fun z : H => U z)^[ν] x = -x) ∧
      (fun z : H => U z)^[2 * ν] = id ∧
      (∀ (coreP : Set (SP × SM)) (coreM : Set (SM × SP)) (D : H →ₗ.[ℂ] H),
        let core : Set (H × H) := { z |
          ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).2) ∈ coreP ∧
          ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).1) ∈ coreM };
        closure core = (D.graph : Set (H × H)) →
        (∀ x y, (x,y) ∈ coreP → (UP x, UM y) ∈ coreP) →
        (∀ x y, (x,y) ∈ coreM → (UM x, UP y) ∈ coreM) →
        (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) ∧
        (∀ x y : H, (x,y) ∈ D.graph ↔ (U x,U y) ∈ D.graph))
 := by
  intro SP SM gP iP gM iM H UP UM Γ ν hν hP hM hΓ
  let e : H ≃ₗ[ℂ] H := (UP.toLinearEquiv.prodCongr UM.toLinearEquiv).withLpCongr 2
  let U : H ≃ₗᵢ[ℂ] H := {
    toLinearEquiv := e
    norm_map' := fun x => by
      apply (sq_eq_sq₀ (norm_nonneg (e x)) (norm_nonneg x)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      change ‖UP (WithLp.ofLp x).1‖ ^ 2 + ‖UM (WithLp.ofLp x).2‖ ^ 2 =
        ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2
      rw [UP.norm_map, UM.norm_map] }
  have hU (x : H) : WithLp.ofLp (U x) = (UP (WithLp.ofLp x).1, UM (WithLp.ofLp x).2) :=
    rfl
  have hComm (x : H) : U (Γ x) = Γ (U x) := by
    apply WithLp.ofLp_injective 2
    simp only [hU, hΓ, map_neg]
  let f : H → H := fun x => U x
  have hPowers (n : ℕ) (x : H) :
      WithLp.ofLp (f^[n] x) =
        ((fun y : SP => UP y)^[n] (WithLp.ofLp x).1,
         (fun y : SM => UM y)^[n] (WithLp.ofLp x).2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', show ∀ z, f z = U z from fun _ => rfl, hU, ih]
  have hSign (x : H) : f^[ν] x = -x := by
    apply WithLp.ofLp_injective 2
    rw [hPowers, hP, hM]
    rfl
  have hOrder := iterate_twice_of_neg f ν hSign
  refine ⟨U, hU, hComm, hSign, hOrder, ?_⟩
  run_tac do
    liftM (b578Boundary "ACTUAL_WITHLP_BLOCK_AND_GRADING")
  intro coreP coreM D core hClosure hCoreP hCoreM
  have hCore (x y : H) (h : (x,y) ∈ core) : (U x,U y) ∈ core := by
    change ((WithLp.ofLp x).1, (WithLp.ofLp y).2) ∈ coreP ∧
      ((WithLp.ofLp x).2, (WithLp.ofLp y).1) ∈ coreM at h
    change ((WithLp.ofLp (U x)).1, (WithLp.ofLp (U y)).2) ∈ coreP ∧
      ((WithLp.ofLp (U x)).2, (WithLp.ofLp (U y)).1) ∈ coreM
    simp only [hU]
    exact ⟨hCoreP _ _ h.1, hCoreM _ _ h.2⟩
  refine ⟨hCore, ?_⟩
  let lift : H × H → H × H := fun z => (U z.1, U z.2)
  have hMaps : Set.MapsTo lift core core := fun z hz => hCore z.1 z.2 hz
  have hCont : Continuous lift := (U.continuous.comp continuous_fst).prodMk
    (U.continuous.comp continuous_snd)
  have hGraph : Set.MapsTo lift (D.graph : Set (H × H)) (D.graph : Set (H × H)) := by
    rw [← hClosure]
    exact hMaps.closure hCont
  have hStable (n : ℕ) (z : H × H) (hz : z ∈ D.graph) : lift^[n] z ∈ D.graph := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hGraph ih
  have hPair (n : ℕ) (x y : H) : lift^[n] (x,y) = (f^[n] x, f^[n] y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ih]
      rfl
  intro x y
  constructor
  · exact fun h => hGraph h
  · intro h
    have hCycle : lift^[2 * ν] (x,y) = (x,y) := by
      rw [hPair, hOrder]
      rfl
    have hn : (2 * ν - 1).succ = 2 * ν := by omega
    have hh := hStable (2 * ν - 1) (U x, U y) h
    change lift^[2 * ν - 1] (lift (x,y)) ∈ D.graph at hh
    rw [← Function.iterate_succ_apply, hn, hCycle] at hh
    exact hh

run_cmd b578Boundary "DECLARATION_2"

run_cmd b578Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameChiralL2SignedActionAndDiracCore
