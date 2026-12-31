import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition
import KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionPullsBackToItsPhysicalTubeFrames
import KnotHolonomy.ProofExecution20261113.OriginalAxisAdaptedRadialFrameHasThePrescribedDeckMatrix
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameTransitionIntertwinesTheSameDeckLift

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisGaugeCreatesItsActualNativeFrame

universe u

private abbrev Sphere := S4StereographicMetric.S4
private abbrev FiberModel := ASDSectors.SU2Model
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B884:{label}:NOT_PASS {← IO.monoMsNow}"
  let out ← IO.getStderr
  out.putStrLn message
  out.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d14ffac24f1f_B884_BOUNDARIES.log" .append fun log => do
      log.putStrLn message
      log.flush

run_cmd recordBoundary "BEGIN"

private theorem complex_smul_section_at (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    (f : Sphere → ℂ) (s : (q : Sphere) → E.Fiber q) (p : Sphere)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f p)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q => TotalSpace.mk' FiberModel q (s q)) p) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q => TotalSpace.mk' FiberModel q (f q • s q)) p := by
  rw [Bundle.contMDiffAt_section] at hs ⊢
  let e := trivializationAt FiberModel E.Fiber p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt FiberModel E.Fiber p
  have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, FiberModel) ∞
      (fun q => f q • (e ⟨q, s q⟩).2) p :=
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := FiberModel)).contMDiff.contMDiffAt.comp p
      (hf.prodMk_space hs)
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.linear ℂ hq).2 (f q) (s q)

private theorem smooth_frame_combination (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    (W : Set Sphere) (hW : IsOpen W) (s : Fin 2 → (p : Sphere) → E.Fiber p)
    (M : Sphere → Mat)
    (hSmooth : ∀ i, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun p => TotalSpace.mk' FiberModel p (s i p)) W)
    (hEntry : ∀ i j, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => M p i j) W) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun p => TotalSpace.mk' FiberModel p (∑ i : Fin 2, M p i j • s i p)) W := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  exact ContMDiffAt.sum_section (t := fun i q => M q i j • s i q) (s := Finset.univ)
    (fun i _ => complex_smul_section_at E _ (s i) p
      ((hEntry i j p hp).contMDiffAt (hW.mem_nhds hp))
      ((hSmooth i p hp).contMDiffAt (hW.mem_nhds hp)))

run_cmd recordBoundary "ACTUAL_COMPLEX_FRAME_COMBINATION_SMOOTHNESS"

private abbrev changeColumns {V : Type u} [AddCommMonoid V] [Module ℂ V]
    (s : Fin 2 → V) (M : Mat) (j : Fin 2) : V :=
  ∑ i : Fin 2, M i j • s i

private theorem read_changed_columns {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (s : Fin 2 → V) (M : Mat) (hs : Orthonormal ℂ s)
    (i j : Fin 2) : inner ℂ (s i) (changeColumns s M j) = M i j := by
  rw [inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp hs, mul_ite, mul_one, mul_zero]
  simp

private theorem changed_columns_unitary {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (d : V [⋀^Fin 2]→L[ℂ] ℂ) (s : Fin 2 → V)
    (M : Mat) (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hs : Orthonormal ℂ s) (hd : d s = 1)
    (hspan : ∀ v : V, (∑ i : Fin 2, inner ℂ (s i) v • s i) = v) :
    Orthonormal ℂ (changeColumns s M) ∧ d (changeColumns s M) = 1 ∧
      ∀ v : V, (∑ i : Fin 2, inner ℂ (changeColumns s M i) v • changeColumns s M i) = v := by
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hM
  have hLeft : M.conjTranspose * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hRight : M * M.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  refine ⟨?_, ?_, ?_⟩
  · apply orthonormal_iff_ite.mpr
    intro i j
    change inner ℂ (∑ k : Fin 2, M k i • s k) (changeColumns s M j) = _
    rw [sum_inner]
    simp_rw [inner_smul_left, read_changed_columns s M hs]
    have hij := congrArg (fun m : Mat => m i j) hLeft
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      starRingEnd_apply] using hij
  · have htop : ⊤ ≤ Submodule.span ℂ (Set.range s) := by
      intro v _
      have hmem : (∑ i : Fin 2, inner ℂ (s i) v • s i) ∈ Submodule.span ℂ (Set.range s) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rwa [hspan v] at hmem
    let b := OrthonormalBasis.mk hs htop
    have hb : (b : Fin 2 → V) = s := OrthonormalBasis.coe_mk hs htop
    have hcoe : (b.toBasis : Fin 2 → V) = s := hb
    have hMatrix : b.toBasis.toMatrix (changeColumns s M) = M := by
      ext i j
      change b.repr (changeColumns s M j) i = M i j
      rw [b.repr_apply_apply, hb]
      exact read_changed_columns s M hs i j
    have heval := congrArg (fun f : V [⋀^Fin 2]→ₗ[ℂ] ℂ => f (changeColumns s M))
      (d.toAlternatingMap.eq_smul_basis_det b.toBasis)
    change d (changeColumns s M) = d (b.toBasis : Fin 2 → V) *
      b.toBasis.det (changeColumns s M) at heval
    simpa only [hcoe, hd, one_mul, b.toBasis.det_apply, hMatrix, hdet] using heval
  · intro v
    let c : Fin 2 → ℂ := fun i => inner ℂ (s i) v
    let w : Fin 2 → ℂ := fun j => inner ℂ (changeColumns s M j) v
    have hw : w = M.conjTranspose *ᵥ c := by
      funext j
      change inner ℂ (∑ i : Fin 2, M i j • s i) v = _
      simp only [sum_inner, inner_smul_left, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, c]
      rfl
    have hr : M *ᵥ w = c := by
      rw [hw, Matrix.mulVec_mulVec, hRight, Matrix.one_mulVec]
    calc
      (∑ j : Fin 2, w j • changeColumns s M j) = ∑ i : Fin 2, (M *ᵥ w) i • s i := by
        simp only [changeColumns, Matrix.mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
      _ = v := by rw [hr]; exact hspan v

run_cmd recordBoundary "EXACT_UNITARY_CHANGE_OF_COLUMNS_AND_NATIVE_DETERMINANT"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
theorem the_original_axis_gauge_creates_its_actual_native_frame :
let S := S4StereographicMetric.S4;
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let F := ASDSectors.SU2Model;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S)
  (A : CovariantDerivative (𝓡 4) F E.Fiber)
  (_hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞),
  let Sect := (p : S) → E.Fiber p;
  let Frame := Fin 2 → Sect;
  let Smooth := fun (O : Set S) (s : Frame) => ∀ i : Fin 2,
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s i p)) O;
  let Unitary := fun (O : Set S) (s : Frame) => ∀ p ∈ O,
    Orthonormal ℂ (fun i : Fin 2 => s i p) ∧ E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ v : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) v • s i p) = v;
  (∀ (f : S → ℂ) (s : Sect), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s p)) →
    ∀ (p : S) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • s q) p v = f p • A s p v + (mvfderiv (𝓡 4) f p v) • s p) →
  let Γ := fun (s : Frame) (p : S) (v : TangentSpace (𝓡 4) p) =>
    Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
  let push := fun (N : E4 → S) (x v : E4) =>
    mfderiv 𝓘(ℝ, E4) (𝓡 4) N x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
  ∀ (θ : ℝ) (τ : K),
    let rot := RoundS4CyclicGeometry.sphereRotate θ;
    let rotate := RoundS4CyclicGeometry.normalRotate θ;
    ∀ (lift : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (rot p)),
      ∀ (U : Set S) (s : Frame), IsOpen U → Smooth U s → Unitary U s →
      ∀ (N : E4 → S) (R : S → E4) (O : Set E4), IsOpen O → MapsTo N O U →
        ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ N →
        let W := N '' O;
        IsOpen W → ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ R W → (∀ x ∈ O, R (N x) = x) →
        MapsTo rotate O O → EqOn (rot ∘ N) (N ∘ rotate) O →
        ∀ T : E4 → K, ContDiffOn ℝ ∞ T O → (∀ x ∈ O, T x ∈ G) →
          let D := fun p : S => Matrix.of (fun i j : Fin 2 => inner ℂ (s i (rot p)) (lift p (s j p)));
          (∀ x ∈ O, (T (rotate x)).conjTranspose * D (N x) * T x = τ) →
          let sT : Frame := fun j p => ∑ i : Fin 2, T (R p) i j • s i p;
          Smooth W sT ∧ Unitary W sT ∧ MapsTo rot W W ∧
          (∀ x ∈ O, Matrix.of (fun i j : Fin 2 => inner ℂ (s i (N x)) (sT j (N x))) = T x) ∧
          (∀ p ∈ W, Matrix.of (fun i j : Fin 2 => inner ℂ (sT i (rot p)) (lift p (sT j p))) = τ) ∧
          ∀ x ∈ O, ∀ v : E4,
            Γ sT (N x) (push N x v) = (T x).conjTranspose * Γ s (N x) (push N x v) * T x +
              (T x).conjTranspose * fderiv ℝ T x v
:= by
  intro S E4 K G F E A hA Sect Frame Smooth Unitary hLeibniz Γ push
    θ τ rot rotate lift U s hU hs hUs N R O hO hNO hN W hW hR hRN hRotate hEquiv
    T hT hTU D hDeck sT
  have hNW : MapsTo N O W := fun _ hx => ⟨_, hx, rfl⟩
  have hWU : W ⊆ U := by
    rintro p ⟨x, hx, rfl⟩
    exact hNO hx
  have hRW : MapsTo R W O := by
    rintro p ⟨x, hx, rfl⟩
    rwa [hRN x hx]
  have hInj : InjOn N O := by
    intro x hx y hy heq
    exact (hRN x hx).symm.trans ((congrArg R heq).trans (hRN y hy))
  have hRotW : MapsTo rot W W := by
    rintro p ⟨x, hx, rfl⟩
    exact ⟨rotate x, hRotate hx, (hEquiv hx).symm⟩
  have hEntry (i j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => T (R p) i j) W := by
    have hTij := contDiffOn_pi.mp (contDiffOn_pi.mp hT i) j
    exact hTij.contMDiffOn.comp hR hRW
  have hsT : Smooth W sT := fun j =>
    smooth_frame_combination E W hW s (T ∘ R) (fun i => (hs i).mono hWU) hEntry j
  have hUsT : Unitary W sT := by
    intro p hp
    obtain ⟨hOrtho, hdet, hspan⟩ := hUs p (hWU hp)
    exact changed_columns_unitary (E.determinant p) (fun i => s i p) (T (R p))
      (hTU (R p) (hRW hp)) hOrtho hdet hspan
  let H : E4 → K := fun x => Matrix.of (fun i j : Fin 2 => inner ℂ (s i (N x)) (sT j (N x)))
  have hRead : EqOn H T O := by
    intro x hx
    ext i j
    change inner ℂ (s i (N x)) (changeColumns (fun k => s k (N x)) (T (R (N x))) j) = T x i j
    rw [hRN x hx]
    exact read_changed_columns _ _ (hUs (N x) (hNO hx)).1 i j
  run_tac liftM (recordBoundary "SAME_NATIVE_FRAME_SMOOTH_UNITARY_AND_LITERAL_GAUGE_READ")
  let DT : S → K := fun p => Matrix.of (fun i j : Fin 2 => inner ℂ (sT i (rot p)) (lift p (sT j p)))
  have hB878 :=
    OriginalPhysicalFrameTransitionIntertwinesTheSameDeckLift.the_original_physical_frame_transition_intertwines_the_same_deck_lift
      E θ lift U W s sT (fun p hp => (hUs p hp).2.2) (fun p hp => (hUsT p hp).2.2)
      N N O O hNO hNW hInj hRotate hRotate hEquiv hEquiv
      id (fun _ hx => hx) (fun _ _ => rfl)
  have hDT : ∀ p ∈ W, DT p = τ := by
    rintro p ⟨x, hx, rfl⟩
    have hRot := hRotate hx
    have hMul := (hB878 x hx).2
    change D (N x) * H x = H (rotate x) * DT (N x) at hMul
    rw [hRead hx, hRead hRot] at hMul
    have hLeft : (T (rotate x)).conjTranspose * T (rotate x) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (hTU (rotate x) hRot)).1
    calc
      DT (N x) = (T (rotate x)).conjTranspose * (T (rotate x) * DT (N x)) := by
        rw [← mul_assoc, hLeft, one_mul]
      _ = (T (rotate x)).conjTranspose * D (N x) * T x := by rw [← hMul, ← mul_assoc]
      _ = τ := hDeck x hx
  run_tac liftM (recordBoundary "B878_EXACT_PHYSICAL_DECK_WITH_SAME_ROTATION_AND_LIFT")
  refine ⟨hsT, hUsT, hRotW, fun x hx => hRead hx, hDT, ?_⟩
  have hB871 :=
    OriginalNativeConnectionPullsBackToItsPhysicalTubeFrames.the_original_native_connection_pulls_back_to_its_physical_tube_frames
      E A hA hLeibniz U W s sT hU hW hs hsT hUs hUsT N N hN hN O O hO hO hNO hNW
  have hIdLaw := hB871.2.2 id contDiffOn_id (fun _ hx => hx) (fun _ _ => rfl)
  intro x hx v
  have hLaw := (hIdLaw.2 x hx).2 v
  have hNear : H =ᶠ[𝓝 x] T :=
    Filter.mem_of_superset (hO.mem_nhds hx) (fun _ hy => hRead hy)
  have hFDeriv : fderiv ℝ H x = fderiv ℝ T x := hNear.fderiv_eq
  have hId : fderiv ℝ (id : E4 → E4) x v = v := by rw [fderiv_id]; rfl
  let pullRead (t : Frame) (x v : E4) : K :=
    ∑ i : Fin 4, v i • Γ t (N x) (push N x (EuclideanSpace.single i (1 : ℝ)))
  change pullRead sT x (fderiv ℝ (id : E4 → E4) x v) =
    (H x).conjTranspose * pullRead s x v * H x + (H x).conjTranspose * fderiv ℝ H x v at hLaw
  rw [hId, hRead hx, hFDeriv] at hLaw
  obtain ⟨hS, hST⟩ := hB871.2.1 x v
  change pullRead s x v = Γ s (N x) (push N x v) at hS
  change pullRead sT x v = Γ sT (N x) (push N x v) at hST
  rwa [hS, hST] at hLaw


run_cmd recordBoundary "ACTUAL_NATIVE_CONNECTION_TRANSITION_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAxisGaugeCreatesItsActualNativeFrame
