import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition
import KnotHolonomy.ProofExecution20261113.OriginalUnitaryDeterminantConnectionHasItsTraceFreeFrameCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisTubeHasItsSmoothRetraction

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisRetractionPullsBackTheSameNativeConnection

universe u v

open Filter
open scoped _root_.Topology

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B896:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B804_B872_B850_PARENTS"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Vec (p : Sphere) := TangentSpace (𝓡 4) p
private abbrev TS := TangentBundle (𝓡 4) Sphere
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private theorem smooth_tangent_map {V : Set Sphere} (hV : IsOpen V) (f : Sphere → Sphere)
    (hf : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f V) :
    ContMDiffOn (𝓡 4).tangent (𝓡 4).tangent ∞ (tangentMap (𝓡 4) (𝓡 4) f)
      ((fun z : TS => z.proj) ⁻¹' V) := by
  have h := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hV.uniqueMDiffOn
  refine h.congr (fun z hz => ?_)
  change (⟨f z.proj,mfderiv (𝓡 4) (𝓡 4) f z.proj z.2⟩ : TS) =
    ⟨f z.proj,mfderivWithin (𝓡 4) (𝓡 4) f V z.proj z.2⟩
  rw [mfderivWithin_of_mem_nhds (hV.mem_nhds hz)]

private theorem smooth_model_clm_at {b : Sphere → E4 →L[ℝ] ℂ} {p : Sphere}
    (h : ∀ w : E4, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => b q w) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,E4 →L[ℝ] ℂ) ∞ b p := by
  let e₁ : E4 ≃L[ℝ] (Fin 4 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let e₂ : (E4 →L[ℝ] ℂ) ≃L[ℝ] (Fin 4 → ℂ) :=
    (e₁.arrowCongr (1 : ℂ ≃L[ℝ] ℂ)).trans (ContinuousLinearEquiv.piRing (Fin 4))
  have hCoords : ContMDiffAt (𝓡 4) 𝓘(ℝ,Fin 4 → ℂ) ∞ (fun q => e₂ (b q)) p :=
    contMDiffAt_pi_space.mpr (fun i => h (e₁.symm (Pi.single i 1)))
  have hRec : (fun q => e₂.symm (e₂ (b q))) = b :=
    funext (fun q => e₂.symm_apply_apply (b q))
  rw [← hRec]
  exact e₂.symm.contDiff.comp_contMDiffAt hCoords

private theorem tangent_entry_smooth {V : Set Sphere} (hV : IsOpen V)
    (a : (p : Sphere) → Vec p →L[ℝ] ℂ)
    (hEval : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℂ) ∞
      (fun z : TS => a z.proj z.2) ((fun z : TS => z.proj) ⁻¹' V)) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,E4 →L[ℝ] ℂ)) ∞
      (fun p => (⟨p,a p⟩ : Bundle.TotalSpace (E4 →L[ℝ] ℂ)
        (fun p : Sphere => Vec p →L[ℝ] ℂ))) V := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt (𝓡 4) 𝓘(ℝ,E4 →L[ℝ] ℂ) ∞
    (fun q => ContinuousLinearMap.inCoordinates E4 (TangentSpace (𝓡 4)) ℂ
      (Bundle.Trivial Sphere ℂ) p q p q (a q)) p
  apply smooth_model_clm_at
  intro w
  let e := trivializationAt E4 (TangentSpace (𝓡 4) (M := Sphere)) p
  have heBase : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E4 (TangentSpace (𝓡 4)) p
  have he : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ,E4)) (𝓡 4).tangent ∞
      e.toOpenPartialHomeomorph.symm (p,w) :=
    (e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.mpr heBase))
  have hframe := he.comp p (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
  have hmem : e.toOpenPartialHomeomorph.symm (p,w) ∈ ((fun z : TS => z.proj) ⁻¹' V) := by
    change (e.toOpenPartialHomeomorph.symm (p,w)).proj ∈ V
    rw [e.proj_symm_apply (e.mem_target.mpr heBase)]
    exact hp
  have hopen : IsOpen ((fun z : TS => z.proj) ⁻¹' V) :=
    hV.preimage (FiberBundle.continuous_proj E4 (TangentSpace (𝓡 4)))
  have hValue := ((hEval _ hmem).contMDiffAt (hopen.mem_nhds hmem)).comp p hframe
  apply hValue.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds heBase] with q hq
  simp only [ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,
    Bundle.Trivial.fiberBundle_trivializationAt',Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply,Function.comp_apply,id_eq]
  change a q (e.symmL ℝ q w) = _
  rw [e.symmL_apply hq,← e.mk_symm hq w]
  rfl

run_cmd recordBoundary "ACTUAL_REAL_CLM_SECTION_FROM_TANGENT_EVALUATION"

theorem the_original_axis_retraction_pulls_back_the_same_native_connection :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (_hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (_hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let Frame := Fin 2 → (p : S) → E.Fiber p;
let Smooth := fun (O : Set S) (s : Frame) =>
  ∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s i p)) O;
let Unitary := fun (O : Set S) (s : Frame) =>
  ∀ p ∈ O, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z;
let Γ := fun (s : Frame) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let readFrame := fun (t s : Frame) (p : S) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (t i p) (s j p));
let E4 := S4StereographicMetric.E4;
let Sect := (p : S) → E.Fiber p;
let GlobalSmooth := fun (s : Sect) => ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
  (fun p => Bundle.TotalSpace.mk' F p (s p));
(∀ s t : Sect, GlobalSmooth s → GlobalSmooth t → ∀ (p : S) (v : Vec p),
  mvfderiv (𝓡 4) (fun q => inner ℂ (s q) (t q)) p v =
    inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)) →
(∀ s t : Sect, GlobalSmooth s → GlobalSmooth t → ∀ (p : S) (v : Vec p),
  mvfderiv (𝓡 4) (fun q => E.determinant q ![s q,t q]) p v =
    E.determinant p ![A s p v,t p] + E.determinant p ![s p,A t p v]) →
∀ (ι : Type v) (J : Set ι) (U V : ι → Set S) (s : ι → Frame)
  (T : Set S) (projectAxis : S → S) (g₀ : ι → ι → S → K),
  IsOpen T → ContMDiffOn (𝓡 4) (𝓡 4) ∞ projectAxis T →
  (∀ i ∈ J, IsOpen (U i) ∧ IsOpen (V i) ∧ V i ⊆ T ∧
    Smooth (U i) (s i) ∧ Unitary (U i) (s i) ∧ MapsTo projectAxis (V i) (U i)) →
  (∀ i ∈ J, ∀ j ∈ J, ∀ p ∈ V i ∩ V j, g₀ i j p = readFrame (s j) (s i) (projectAxis p)) →
  ∃ a : ι → Fin 2 → Fin 2 → (p : S) → Vec p →L[ℝ] ℂ,
    let val := fun (i : ι) (p : S) (u : Vec p) => Matrix.of (fun j k : Fin 2 => a i j k p u);
    (∀ i ∈ J, ∀ p ∈ V i, ∀ u : Vec p,
      val i p u = Γ (s i) (projectAxis p) (mfderiv (𝓡 4) (𝓡 4) projectAxis p u)) ∧
    (∀ i ∈ J, ∀ j k : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,E4 →L[ℝ] ℂ)) ∞
      (fun p => (⟨p,a i j k p⟩ :
        Bundle.TotalSpace (E4 →L[ℝ] ℂ) (fun p : S => Vec p →L[ℝ] ℂ))) (V i)) ∧
    (∀ i ∈ J, ∀ p ∈ V i, ∀ u : Vec p,
      (val i p u).conjTranspose = -(val i p u) ∧ Matrix.trace (val i p u) = 0) ∧
    ∀ i ∈ J, ∀ j ∈ J, ∀ p ∈ V i ∩ V j, ∀ u : Vec p,
      Matrix.of (fun row col : Fin 2 =>
        (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun q => g₀ i j q row col) p u)) =
        g₀ i j p * val i p u - val j p u * g₀ i j p := by
  intro E A hA hC S F K Vec' Frame Smooth Unitary Γ readFrame E4' Sect GlobalSmooth
    hHermitian hDeterminant ι J U V s T projectAxis g₀ hT hProject hCharts hChange
  let d (p : S) := mfderiv (𝓡 4) (𝓡 4) projectAxis p
  let a (i : ι) (j k : Fin 2) (p : S) : Vec' p →L[ℝ] ℂ :=
    ((innerSL ℂ (s i j (projectAxis p))).restrictScalars ℝ).comp
      ((A (s i k) (projectAxis p)).comp (d p))
  refine ⟨a,?_⟩
  intro val
  have hValue (i : ι) (p : S) (w : Vec' p) :
      val i p w = Γ (s i) (projectAxis p) (d p w) := by
    apply Matrix.ext
    intro j k
    let x := projectAxis p
    let v := A (s i k) x (d p w)
    change innerSL ℂ (s i j x) v = inner ℂ (s i j x) v
    rfl
  have hParent :=
    OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
      E A hA hC
  refine ⟨fun i _ p _ w => hValue i p w,?_,?_,?_⟩
  · intro i hi j k
    obtain ⟨hUi,hVi,hVT,hSmooth,hUnit,hMap⟩ := hCharts i hi
    have hEval := hParent.1 (U i) (s i) hUi hSmooth j k
    have hPull := hEval.comp (smooth_tangent_map hVi projectAxis (hProject.mono hVT))
      (fun z hz => hMap hz)
    refine tangent_entry_smooth hVi (a i j k) (hPull.congr (fun z _ => ?_))
    exact congrArg (fun M : K => M j k) (hValue i z.proj z.2)
  · intro i hi p hp w
    obtain ⟨hUi,_,_,hSmooth,hUnit,hMap⟩ := hCharts i hi
    rw [hValue i p w]
    exact (OriginalUnitaryDeterminantConnectionHasItsTraceFreeFrameCoefficients.the_original_unitary_determinant_connection_has_its_trace_free_frame_coefficients
      E A hHermitian hDeterminant (U i) (s i) hUi hSmooth hUnit).1
      (projectAxis p) (hMap hp) (d p w)
  · intro i hi j hj p hp w
    obtain ⟨hUi,hVi,hVTi,hSmoothi,hUniti,hMapi⟩ := hCharts i hi
    obtain ⟨hUj,hVj,_,hSmoothj,hUnitj,hMapj⟩ := hCharts j hj
    let g : S → Mat := readFrame (s j) (s i)
    let gInv : S → Mat := readFrame (s i) (s j)
    let x := projectAxis p
    let u : Vec' x := d p w
    have hx : x ∈ U i ∩ U j := ⟨hMapi hp.1,hMapj hp.2⟩
    have hFrames := hParent.2.1 (U i) (U j) (s i) (s j)
      hUi hUj hSmoothi hSmoothj hUniti hUnitj
    have hGSmooth (r c : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => g q r c) (U i ∩ U j) :=
      hFrames.1 r c
    have hg₀ : g₀ i j p = g x := hChange i hi j hj p hp
    have hProjectDiff : MDifferentiableAt (𝓡 4) (𝓡 4) projectAxis p :=
      (hProject.contMDiffAt (hT.mem_nhds (hVTi hp.1))).mdifferentiableAt (by simp)
    let dg : Mat := Matrix.of (fun r c : Fin 2 => mvfderiv (𝓡 4) (fun q => g q r c) x u)
    have hDiff :
        Matrix.of (fun r c : Fin 2 =>
          (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (fun q => g₀ i j q r c) p w)) = dg := by
      apply Matrix.ext
      intro r c
      have hGerm : (fun q => g₀ i j q r c) =ᶠ[𝓝 p] (fun q => g q r c) ∘ projectAxis := by
        filter_upwards [(hVi.inter hVj).mem_nhds hp] with q hq
        exact congrArg (fun M : Mat => M r c) (hChange i hi j hj q hq)
      have hGDiff : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (fun q => g q r c) x :=
        ((hGSmooth r c).contMDiffAt ((hUi.inter hUj).mem_nhds hx)).mdifferentiableAt (by simp)
      exact (DFunLike.congr_fun (hGerm.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℂ))) w).trans
        (mfderiv_comp_apply p hGDiff hProjectDiff w)
    have hVals := hFrames.2.2 x hx
    have hInv : gInv x * g x = 1 := hVals.2.2.2.1
    have hΓ : Γ (s j) x u = g x * Γ (s i) x u * gInv x - dg * gInv x :=
      hVals.2.2.2.2 u
    have hRight : Γ (s j) x u * g x = g x * Γ (s i) x u - dg := by
      have h := congrArg (fun M : Mat => M * g x) hΓ
      simpa only [sub_mul,mul_assoc,hInv,mul_one] using h
    rw [hDiff,hg₀,hValue,hValue]
    change dg = g x * Γ (s i) x u - Γ (s j) x u * g x
    rw [hRight]
    abel

run_cmd recordBoundary "SAME_AXIS_PULLBACK_AND_CONNECTION_TRANSITION"

end KnotHolonomy.ProofExecution20261113.OriginalAxisRetractionPullsBackTheSameNativeConnection
