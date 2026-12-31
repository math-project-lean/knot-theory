import KnotHolonomy.ProofExecution20261113.S4OriginalDeterminantMakesTheFundamentalCurvatureTraceless
import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitaryDeterminantConnectionHasItsTraceFreeFrameCoefficients

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B872:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_01ceb67b4665_B872_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B872" then
    IO.FS.withFile "B872_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Model := ASDSectors.SU2Model

private theorem smoothLocalColumnGerm (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    {O : Set Sphere} (hO : IsOpen O) (s : (x : Sphere) → E.Fiber x)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
      (fun x => Bundle.TotalSpace.mk' Model x (s x)) O)
    {p : Sphere} (hp : p ∈ O) :
    ∃ σ : (x : Sphere) → E.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
        (fun x => Bundle.TotalSpace.mk' Model x (σ x)) ∧
      ∀ᶠ x in 𝓝 p, σ x = s x := by
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
    (hO.mem_nhds hp)
  let σ : (x : Sphere) → E.Fiber x := fun x => χ x • s x
  refine ⟨σ,?_,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · exact χ.contMDiffAt.smul_section ((hs x (hχ hx)).contMDiffAt (hO.mem_nhds (hχ hx)))
    · have hZero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact notMem_support.mp (fun h => hy (subset_closure h))
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := Model)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hZero] with y hy
      simp [σ,hy,Bundle.zeroSection]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [σ,hx]

private theorem mvfderivConstantGerm {p : Sphere} {f : Sphere → ℂ} {a : ℂ}
    (he : f =ᶠ[𝓝 p] fun _ => a) :
    mvfderiv (𝓡 4) f p = 0 := by
  unfold mvfderiv
  rw [he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ)),mfderiv_const]
  simp

run_cmd recordBoundary "ACTUAL_LOCAL_SECTIONS_AND_CONSTANT_DERIVATIVE_GERMS"

private theorem pairOfFinTwo {V : Type u} (v : Fin 2 → V) : ![v 0,v 1] = v := by
  funext i
  fin_cases i <;> rfl

private theorem determinantColumnExpansion {V : Type u} [AddCommMonoid V] [Module ℂ V]
    (d : V [⋀^Fin 2]→ₗ[ℂ] ℂ) (a b : V) (h : d ![a,b] = 1)
    (α β γ δ : ℂ) :
    d ![α • a + β • b,b] = α ∧ d ![a,γ • a + δ • b] = δ := by
  have update0 (v : V) : Function.update ![a,b] (0 : Fin 2) v = ![v,b] := by
    funext i
    fin_cases i <;> simp
  have update1 (v : V) : Function.update ![a,b] (1 : Fin 2) v = ![a,v] := by
    funext i
    fin_cases i <;> simp
  have add0 (x y : V) : d ![x+y,b] = d ![x,b] + d ![y,b] := by
    simpa only [update0] using d.map_update_add ![a,b] 0 x y
  have add1 (x y : V) : d ![a,x+y] = d ![a,x] + d ![a,y] := by
    simpa only [update1] using d.map_update_add ![a,b] 1 x y
  have smul0 (c : ℂ) (x : V) : d ![c • x,b] = c * d ![x,b] := by
    simpa only [update0,smul_eq_mul] using d.map_update_smul ![a,b] 0 c x
  have smul1 (c : ℂ) (x : V) : d ![a,c • x] = c * d ![a,x] := by
    simpa only [update1,smul_eq_mul] using d.map_update_smul ![a,b] 1 c x
  have repeated (x : V) : d ![x,x] = 0 :=
    d.map_eq_zero_of_eq ![x,x] (i := 0) (j := 1) rfl (by decide)
  constructor
  · rw [add0,smul0,smul0,h,repeated,mul_one,mul_zero,add_zero]
  · rw [add1,smul1,smul1,h,repeated,mul_one,mul_zero,zero_add]

run_cmd recordBoundary "ORDERED_DETERMINANT_COLUMN_EXPANSION"

theorem the_original_unitary_determinant_connection_has_its_trace_free_frame_coefficients :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let Section := (p : S) → E.Fiber p;
let SmoothOn := fun (O : Set S) (s : Section) =>
  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s p)) O;
let Smooth := fun (s : Section) =>
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s p));
(∀ s t : Section, Smooth s → Smooth t → ∀ (p : S) (v : Vec p),
    mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
      inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)) →
(∀ s t : Section, Smooth s → Smooth t → ∀ (p : S) (v : Vec p),
    mvfderiv (𝓡 4) (fun q => E.determinant q ![s q, t q]) p v =
      E.determinant p ![A s p v, t p] + E.determinant p ![s p, A t p v]) →
let Frame := Fin 2 → Section;
let Γ := fun (s : Frame) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let E4 := S4StereographicMetric.E4;
let push := fun (N : E4 → S) (x v : E4) =>
  mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
∀ (O : Set S) (s : Frame), IsOpen O →
  (∀ i : Fin 2, SmoothOn O (s i)) →
  (∀ p ∈ O, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) →
  (∀ p ∈ O, ∀ v : Vec p, (Γ s p v).conjTranspose = -(Γ s p v) ∧ Matrix.trace (Γ s p v) = 0) ∧
  ∀ (N : E4 → S) (x : E4), N x ∈ O → ∀ v : E4,
    let B : K := Γ s (N x) (push N x v);
    B.conjTranspose = -B ∧ Matrix.trace B = 0 := by
  intro E A S F K Vec Section SmoothOn Smooth hHermitian hDeterminant
    Frame Γ E4 push O s hO hSmooth hFrame
  have hPoint (p : S) (hp : p ∈ O) (v : Vec p) :
      (Γ s p v).conjTranspose = -(Γ s p v) ∧ Matrix.trace (Γ s p v) = 0 := by
    have hColumns (j : Fin 2) := smoothLocalColumnGerm E hO (s j) (hSmooth j) hp
    choose σ hσ hg using hColumns
    have hDeriv (j : Fin 2) : A (σ j) p = A (s j) p := by
      apply A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hσ j).contMDiffAt.mdifferentiableAt (by simp))
        (((hSmooth j p hp).contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))
        Filter.univ_mem
      exact hg j
    have hAt (j : Fin 2) : σ j p = s j p := (hg j).self_of_nhds
    constructor
    · ext i j
      have hPairGerm :
          (fun q => inner ℂ (σ i q) (σ j q)) =ᶠ[𝓝 p] fun _ => if i = j then 1 else 0 := by
        filter_upwards [hg i,hg j,hO.mem_nhds hp] with q hqi hqj hq
        rw [hqi,hqj]
        exact (orthonormal_iff_ite.mp (hFrame q hq).1) i j
      have h := hHermitian (σ i) (σ j) (hσ i) (hσ j) p v
      rw [mvfderivConstantGerm hPairGerm,_root_.zero_apply,hDeriv i,hDeriv j,hAt i,hAt j] at h
      change star (inner ℂ (s j p) (A (s i) p v)) = -inner ℂ (s i p) (A (s j) p v)
      calc
        _ = inner ℂ (A (s i) p v) (s j p) := inner_conj_symm _ _
        _ = _ := eq_neg_of_add_eq_zero_left h.symm
    · have hOne (q : S) (hq : q ∈ O) : E.determinant q ![s 0 q,s 1 q] = 1 := by
        rw [pairOfFinTwo (fun i => s i q)]
        exact (hFrame q hq).2.1
      have hDetGerm :
          (fun q => E.determinant q ![σ 0 q,σ 1 q]) =ᶠ[𝓝 p] fun _ => (1 : ℂ) := by
        filter_upwards [hg 0,hg 1,hO.mem_nhds hp] with q h0 h1 hq
        rw [h0,h1]
        exact hOne q hq
      have h := hDeterminant (σ 0) (σ 1) (hσ 0) (hσ 1) p v
      rw [mvfderivConstantGerm hDetGerm,_root_.zero_apply,hDeriv 0,hDeriv 1,hAt 0,hAt 1] at h
      have hSpan (j : Fin 2) :
          Γ s p v 0 j • s 0 p + Γ s p v 1 j • s 1 p = A (s j) p v := by
        change inner ℂ (s 0 p) (A (s j) p v) • s 0 p +
          inner ℂ (s 1 p) (A (s j) p v) • s 1 p = A (s j) p v
        simpa only [Fin.sum_univ_two] using (hFrame p hp).2.2 (A (s j) p v)
      have hExpand := determinantColumnExpansion (E.determinant p).toAlternatingMap
        (s 0 p) (s 1 p) (hOne p hp) (Γ s p v 0 0) (Γ s p v 1 0) (Γ s p v 0 1) (Γ s p v 1 1)
      have hFirst : E.determinant p ![A (s 0) p v,s 1 p] = Γ s p v 0 0 := by
        rw [← hSpan 0]
        exact hExpand.1
      have hSecond : E.determinant p ![s 0 p,A (s 1) p v] = Γ s p v 1 1 := by
        rw [← hSpan 1]
        exact hExpand.2
      rw [hFirst,hSecond] at h
      rw [Matrix.trace_fin_two]
      exact h.symm
  exact ⟨hPoint,fun N x hx v => hPoint (N x) hx (push N x v)⟩

run_cmd recordBoundary "PHYSICAL_PUSH_HAS_SAME_TRACE_FREE_COEFFICIENT"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitaryDeterminantConnectionHasItsTraceFreeFrameCoefficients
