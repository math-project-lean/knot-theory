import KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientHasNativeRegularLocalInverses
import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition

noncomputable section
open Set Filter Function Manifold Bundle KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularQuotientDescendsTheSameInvariantOneForm


private abbrev Sphere := S4StereographicMetric.S4
private abbrev Coord := S4StereographicMetric.E4
private abbrev Tangent := TangentBundle (𝓡 4) Sphere
private abbrev VecAt (p : Sphere) := TangentSpace (𝓡 4) p

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B897:{label}:NOT_PASS {← IO.monoMsNow}"
  let out ← IO.getStderr
  out.putStrLn message
  out.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_678970e5b413_B897_BOUNDARIES.log" .append fun log => do
      log.putStrLn message
      log.flush

run_cmd recordBoundary "BEGIN"

private abbrev differential (f : Sphere → Sphere) (p : Sphere) : VecAt p →L[ℝ] VecAt (f p) :=
  mfderiv (𝓡 4) (𝓡 4) f p

private theorem derivative_of_inverse_germ {f g : Sphere → Sphere} {p : Sphere}
    (hg : MDifferentiableAt (𝓡 4) (𝓡 4) g (f p))
    (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f p)
    (h : g ∘ f =ᶠ[𝓝 p] id) :
    (differential g (f p)).comp (differential f p) = ContinuousLinearMap.id ℝ (VecAt p) := by
  apply ContinuousLinearMap.ext
  intro v
  have hChain : (differential g (f p) (differential f p v) : Coord) =
      (differential (g ∘ f) p v : Coord) := (mfderiv_comp_apply p hg hf v).symm
  have hSame := h.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have hGerm : (differential (g ∘ f) p v : Coord) = (differential id p v : Coord) :=
    DFunLike.congr_fun hSame v
  have hId : (differential id p v : Coord) = (v : Coord) :=
    DFunLike.congr_fun (mfderiv_id (I := 𝓡 4) (x := p)) v
  exact hChain.trans (hGerm.trans hId)

private abbrev tangentLift (r : Sphere → Sphere) (t : Tangent) : Tangent :=
  ⟨r t.proj, differential r t.proj t.snd⟩

private theorem tangent_lift_smooth_at (r : Sphere → Sphere) (t : Tangent)
    (hr : ContMDiffAt (𝓡 4) (𝓡 4) ∞ r t.proj) :
    ContMDiffAt (𝓡 4).tangent (𝓡 4).tangent ∞ (tangentLift r) t := by
  let base : Tangent → Sphere := fun z => z.proj
  have hBase : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞ base t :=
    (Bundle.contMDiff_proj (TangentSpace (𝓡 4))).contMDiffAt
  let target : Tangent → Sphere := r ∘ base
  have hTarget : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞ target t := hr.comp t hBase
  let L (z : Tangent) : VecAt (base z) →L[ℝ] VecAt (target z) := differential r z.proj
  have hL : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, Coord →L[ℝ] Coord) ∞
      (fun z : Tangent => ContinuousLinearMap.inCoordinates Coord
        (TangentSpace (𝓡 4) (M := Sphere)) Coord (TangentSpace (𝓡 4) (M := Sphere))
        (base t) (base z) (target t) (target z) (L z)) t :=
    (hr.mfderiv_const (m := ∞) (by simp)).comp t hBase
  have hVec : ContMDiffAt (𝓡 4).tangent (𝓡 4).tangent ∞
      (fun z : Tangent => (⟨base z, z.snd⟩ : Tangent)) t := contMDiffAt_id
  exact ContMDiffAt.clm_apply_of_inCoordinates hL hVec hTarget

run_cmd recordBoundary "ACTUAL_INVERSE_DIFFERENTIAL_AND_TANGENT_SMOOTHNESS"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
theorem the_original_angular_quotient_descends_the_same_invariant_one_form :
let E5 := S4StereographicMetric.E5;
let S := S4StereographicMetric.S4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let regular : Set S := {p | z5 (p : E5) ≠ 0};
let normal := fun (ν : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν;
let Smooth := fun (O : Set S) (a : (p : S) → Vec p →L[ℝ] K) =>
  ∀ i j : Fin 2, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
    (fun t : TangentBundle (𝓡 4) S => a t.proj t.snd i j)
    ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' O);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let R := fun k : ℕ => RoundS4CyclicGeometry.sphereRotate ((k : ℝ) * θ);
  ∀ (q : ContinuousMap S S),
    IsOpenMap q →
    (∀ p : S, (q p : E5) 0 = (p : E5) 0 ∧ (q p : E5) 1 = (p : E5) 1 ∧
      (q p : E5) 2 = (p : E5) 2 ∧ z5 (q p : E5) = normal ν (z5 (p : E5))) →
    (∀ p x : S, q p = q x ↔ ∃ k : ℕ, k < ν ∧ x = R k p) →
    ∀ (U : Set S), IsOpen U → (∀ p ∈ U, ∀ x : S, q p = q x → x ∈ U) →
      let O := U ∩ regular;
      let V := q '' O;
      ∀ (a : (p : S) → Vec p →L[ℝ] K), Smooth O a →
        (∀ p ∈ O, ∀ k : ℕ, k < ν → ∀ u : Vec p,
          a (R k p) (mfderiv (𝓡 4) (𝓡 4) (R k) p u) = a p u) →
        ∃ B : (p : S) → Vec p →L[ℝ] K,
          IsOpen V ∧ Smooth V B ∧
          (∀ p ∈ O, ∀ u : Vec p, B (q p) (mfderiv (𝓡 4) (𝓡 4) q p u) = a p u) ∧
          (∀ y ∈ V, ∀ v : Vec y, ∃ (p : S) (u : Vec p),
            p ∈ O ∧ q p = y ∧ v = (show Vec y from
              (mfderiv (𝓡 4) (𝓡 4) q p u : Vec (q p)))) ∧
          ∀ B' : (p : S) → Vec p →L[ℝ] K,
            (∀ p ∈ O, ∀ u : Vec p, B' (q p) (mfderiv (𝓡 4) (𝓡 4) q p u) = a p u) →
            ∀ y ∈ V, B' y = B y
:= by
  intro E5 S K Vec z5 regular normal Smooth ν ell hpos hlt θ R q hqOpen hqValues hFibres
    U hU hSat O V a ha hInvariant
  classical
  obtain ⟨hRegOpen, hRegular, _, hqSmooth, hLocal⟩ :=
    OriginalSphereAngularQuotientHasNativeRegularLocalInverses.the_original_sphere_angular_quotient_has_native_regular_local_inverses
      ν ell hpos hlt q hqValues
  have hO : IsOpen O := hU.inter hRegOpen
  have hV : IsOpen V := hqOpen O hO
  have hQAt (p : S) (hp : p ∈ O) : MDifferentiableAt (𝓡 4) (𝓡 4) q p :=
    ((hqSmooth p hp.2).contMDiffAt (hRegOpen.mem_nhds hp.2)).mdifferentiableAt (by simp)
  have hSheet (p : S) (hp : p ∈ O) : ∃ r : S → S, r (q p) = p ∧
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ r (q p) ∧ q ∘ r =ᶠ[𝓝 (q p)] id ∧ r ∘ q =ᶠ[𝓝 p] id := by
    obtain ⟨r4, _, _, hBase, hSmooth, hRight, hLeft⟩ := hLocal p hp.2 false
    exact ⟨_, hBase, hSmooth, hRight, hLeft⟩
  let r (p : S) (hp : p ∈ O) := Classical.choose (hSheet p hp)
  have hr (p : S) (hp : p ∈ O) := Classical.choose_spec (hSheet p hp)
  have hrBase (p : S) (hp : p ∈ O) : r p hp (q p) = p := (hr p hp).1
  let j (p : S) (hp : p ∈ O) : Vec (q p) →L[ℝ] Vec p := differential (r p hp) (q p)
  have hLeft (p : S) (hp : p ∈ O) (v : Vec p) :
      j p hp (differential q p v) = v :=
    DFunLike.congr_fun
      (derivative_of_inverse_germ ((hr p hp).2.1.mdifferentiableAt (by simp))
        (hQAt p hp) (hr p hp).2.2.2) v
  have hRight (p : S) (hp : p ∈ O) (v : Vec (q p)) :
      differential q p (j p hp v) = v := by
    have hqAt : MDifferentiableAt (𝓡 4) (𝓡 4) q (r p hp (q p)) :=
      (hrBase p hp).symm ▸ hQAt p hp
    have h := DFunLike.congr_fun
      (derivative_of_inverse_germ hqAt ((hr p hp).2.1.mdifferentiableAt (by simp))
        (hr p hp).2.2.1) v
    change differential q (r p hp (q p)) (j p hp v) = v at h
    have hBase := congrArg (fun z : S => (differential q z (j p hp v) : Coord)) (hrBase p hp)
    exact hBase.symm.trans h
  have hOrbit (k : ℕ) (hk : k < ν) (p : S) : q (R k p) = q p :=
    ((hFibres p (R k p)).mpr ⟨k, hk, rfl⟩).symm
  have hRotateO (k : ℕ) (hk : k < ν) (p : S) (hp : p ∈ O) : R k p ∈ O := by
    refine ⟨hSat p hp.1 (R k p) (hOrbit k hk p).symm, (hRegular (R k p)).mp ?_⟩
    rw [hOrbit k hk p]
    exact (hRegular p).mpr hp.2
  have hDerivativeOrbit (k : ℕ) (hk : k < ν) (p : S) (hp : p ∈ O) (v : Vec p) :
      differential q (R k p) (differential (R k) p v) = differential q p v := by
    have hRotDiff : MDifferentiableAt (𝓡 4) (𝓡 4) (R k) p :=
      (RoundS4CyclicGeometry.sphereRotate_smooth ((k : ℝ) * θ)).mdifferentiableAt (by simp)
    have hqR : (q : S → S) ∘ R k = q := funext (hOrbit k hk)
    calc
      _ = differential ((q : S → S) ∘ R k) p v :=
        (mfderiv_comp_apply p (hQAt (R k p) (hRotateO k hk p hp)) hRotDiff v).symm
      _ = _ := by rw [hqR]
  run_tac liftM (recordBoundary "B851_INVERSE_TANGENT_AND_ACTUAL_DECK_CHAIN_RULE")
  let C (p : S) (hp : p ∈ O) : Vec (q p) →L[ℝ] K := (a p).comp (j p hp)
  have hRead (p : S) (hp : p ∈ O) (v : Vec p) : C p hp (differential q p v) = a p v := by
    change a p (j p hp (differential q p v)) = a p v
    rw [hLeft p hp v]
  have hSame (p p' : S) (hp : p ∈ O) (hp' : p' ∈ O) (he : q p = q p') :
      C p hp = C p' hp' := by
    obtain ⟨k, hk, hpR⟩ := (hFibres p p').mp he
    subst p'
    apply ContinuousLinearMap.ext
    intro v
    let u := j p hp v
    have hLift : differential q p u = v := hRight p hp v
    calc
      C p hp v = C p hp (differential q p u) := congrArg (C p hp) hLift.symm
      _ = a p u := hRead p hp u
      _ = a (R k p) (differential (R k) p u) := (hInvariant p hp k hk u).symm
      _ = C (R k p) hp' (differential q (R k p) (differential (R k) p u)) :=
        (hRead (R k p) hp' (differential (R k) p u)).symm
      _ = C (R k p) hp' v := congrArg (C (R k p) hp') ((hDerivativeOrbit k hk p hp u).trans hLift)
  have hLift (y : S) (hy : y ∈ V) : ∃ p, p ∈ O ∧ q p = y := hy
  let chosenForm (y : S) (hy : y ∈ V) : Vec y →L[ℝ] K :=
    C (Classical.choose (hLift y hy)) (Classical.choose_spec (hLift y hy)).1
  let B (y : S) : Vec y →L[ℝ] K := if hy : y ∈ V then chosenForm y hy else 0
  have hValue (p : S) (hp : p ∈ O) : B (q p) = C p hp := by
    have hy : q p ∈ V := ⟨p, hp, rfl⟩
    dsimp only [B]
    rw [dite_eq_left hy]
    exact hSame _ p (Classical.choose_spec (hLift (q p) hy)).1 hp
      (Classical.choose_spec (hLift (q p) hy)).2
  have hPull (p : S) (hp : p ∈ O) (v : Vec p) : B (q p) (differential q p v) = a p v := by
    rw [hValue p hp]
    exact hRead p hp v
  run_tac liftM (recordBoundary "SAME_INVARIANT_COVECTOR_THROUGH_EVERY_LIFT")
  have hSmooth : Smooth V B := by
    intro i k t ht
    obtain ⟨p, hp, hpy⟩ := hLift t.proj ht
    have hr0 := hrBase p hp
    have hrSmooth := (hr p hp).2.1
    have hrMem : r p hp (q p) ∈ O := by rwa [hr0]
    have hNearO : ∀ᶠ y in 𝓝 (q p), r p hp y ∈ O :=
      hrSmooth.continuousAt (hO.mem_nhds hrMem)
    have hNearC1 : ∀ᶠ y in 𝓝 (q p), ContMDiffAt (𝓡 4) (𝓡 4) 1 (r p hp) y :=
      (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp (hrSmooth.of_le (by simp))
    have hNearRight : (q : S → S) ∘ r p hp =ᶠ[𝓝 (q p)] id := (hr p hp).2.2.1
    have hNearRead : ∀ᶠ y in 𝓝 (q p), ∀ v : Vec y,
        B y v = a (r p hp y) (differential (r p hp) y v) := by
      filter_upwards [hNearO, hNearC1, hNearRight, hNearRight.eventually_nhds]
        with y hyO hyC1 hyR hyGerm
      have hqRy : q (r p hp y) = y := hyR
      intro v
      have hRightV : differential q (r p hp y) (differential (r p hp) y v) = v :=
        DFunLike.congr_fun (derivative_of_inverse_germ (hQAt (r p hp y) hyO)
          (hyC1.mdifferentiableAt (by simp)) hyGerm) v
      calc
        B y v = B (q (r p hp y)) v := (congrArg (fun z : S => B z v) hqRy).symm
        _ = B (q (r p hp y)) (differential q (r p hp y) (differential (r p hp) y v)) :=
          congrArg (B (q (r p hp y))) hRightV.symm
        _ = _ := hPull (r p hp y) hyO _
    let tr := tangentLift (r p hp)
    have htrBase : (tr t).proj = p := by
      change r p hp t.proj = p
      rwa [← hpy]
    have htrMem : (tr t).proj ∈ O := by rwa [htrBase]
    have hEval : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
        (fun z : Tangent => a z.proj z.snd i k) (tr t) :=
      ((ha i k) (tr t) htrMem).contMDiffAt
        ((hO.preimage (FiberBundle.continuous_proj Coord (TangentSpace (𝓡 4)))).mem_nhds htrMem)
    have hTr : ContMDiffAt (𝓡 4).tangent (𝓡 4).tangent ∞ tr t :=
      tangent_lift_smooth_at (r p hp) t (hpy ▸ hrSmooth)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hEval.comp t hTr).congr_of_eventuallyEq
    rw [hpy] at hNearRead
    have hNearT : ∀ᶠ z : Tangent in 𝓝 t, ∀ v : Vec z.proj,
        B z.proj v = a (r p hp z.proj) (differential (r p hp) z.proj v) :=
      (FiberBundle.continuous_proj Coord (TangentSpace (𝓡 4))).continuousAt hNearRead
    filter_upwards [hNearT] with z hz
    exact congrArg (fun m : K => m i k) (hz z.snd)
  run_tac liftM (recordBoundary "LOCAL_SHEET_READ_AND_SMOOTH_TANGENT_EVALUATION")
  refine ⟨B, hV, hSmooth, hPull, ?_, ?_⟩
  · intro y hy v
    obtain ⟨p, hp, rfl⟩ := hLift y hy
    exact ⟨p, j p hp v, hp, rfl, (hRight p hp v).symm⟩
  · intro B' hB' y hy
    obtain ⟨p, hp, rfl⟩ := hLift y hy
    apply ContinuousLinearMap.ext
    intro v
    have hLiftV := hRight p hp v
    rw [← hLiftV, hB' p hp, hPull p hp]


run_cmd recordBoundary "ACTUAL_DESCENT_EXISTENCE_AND_UNIQUENESS_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAngularQuotientDescendsTheSameInvariantOneForm
