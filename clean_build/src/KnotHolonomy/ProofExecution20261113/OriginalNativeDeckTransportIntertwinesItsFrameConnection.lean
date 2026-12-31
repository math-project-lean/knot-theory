import KnotHolonomy.ProofExecution20261113.S4OriginalFirstLineIsParallelOnItsPhysicalDisks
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

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeDeckTransportIntertwinesItsFrameConnection

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B873:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B778_B784_B804_PARENTS"

private abbrev S4 := S4StereographicMetric.S4
private abbrev C2 := ASDSectors.SU2Model
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private abbrev Section (E : ASDSectors.NativeSU2Bundle.{u} S4) := (p : S4) → E.Fiber p

private abbrev smoothAtSection (E : ASDSectors.NativeSU2Bundle.{u} S4) (s : Section E) (p : S4) :=
  ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
    (fun q => Bundle.TotalSpace.mk' C2 q (s q)) p

private theorem smoothAt_of_fibre_germ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    {s t : Section E} {p : S4} (hs : smoothAtSection E s p)
    (h : ∀ᶠ q in 𝓝 p, s q = t q) : smoothAtSection E t p := by
  apply hs.congr_of_eventuallyEq
  filter_upwards [h] with q hq
  exact congrArg (Bundle.TotalSpace.mk' C2 q) hq.symm

private theorem global_section_germ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (O : Set S4) (hO : IsOpen O) (s : Section E)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun q => Bundle.TotalSpace.mk' C2 q (s q)) O)
    (p : S4) (hp : p ∈ O) :
    ∃ σ : Section E, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun q => Bundle.TotalSpace.mk' C2 q (σ q)) ∧ (∀ᶠ q in 𝓝 p, σ q = s q) := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
    (hO.mem_nhds hp)
  let σ : Section E := fun q => χ q • s q
  refine ⟨σ, ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ tsupport χ
    · exact χ.contMDiffAt.smul_section (hs.contMDiffAt (hO.mem_nhds (hχ hq)))
    · have hzero : ∀ᶠ x in 𝓝 q, χ x = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with x hx
        have hn : x ∉ support χ := fun h => hx (subset_closure h)
        simpa [Function.mem_support] using hn
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := C2)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with x hx
      simp [σ,hx,Bundle.zeroSection]
  · filter_upwards [χ.eventuallyEq_one] with q hq
    simp [σ,hq]

private theorem cast_section {B : Type} {V : B → Type u} (s : ∀ p, V p)
    {p q : B} (h : p = q) : cast (congrArg V h) (s p) = s q := by
  cases h
  rfl

private theorem cast_lift_section {B : Type} {V : B → Type u} {R : B → B}
    (L : ∀ p, V p → V (R p)) (s : ∀ p, V p) {p q : B}
    (h : p = q) (hr : R p = R q) :
    cast (congrArg V hr) (L p (s p)) = L q (s q) := by
  subst p
  rfl

private theorem transported_frame_values (E : ASDSectors.NativeSU2Bundle.{u} S4)
    {R : S4 → S4} (L : ∀ p : S4, E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (hDet : ∀ (p : S4) (v w : E.Fiber p),
      E.determinant (R p) ![L p v,L p w] = E.determinant p ![v,w])
    (p : S4) (s : Fin 2 → E.Fiber p) (t : Fin 2 → E.Fiber (R p))
    (hEq : ∀ i, t i = L p (s i))
    (hs : Orthonormal ℂ s ∧ E.determinant p s = 1 ∧
      ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i) z • s i) = z) :
    Orthonormal ℂ t ∧ E.determinant (R p) t = 1 ∧
      ∀ z : E.Fiber (R p), (∑ i : Fin 2, inner ℂ (t i) z • t i) = z := by
  refine ⟨?_,?_,?_⟩
  · have h : t = (L p) ∘ s := funext hEq
    rw [h]
    exact hs.1.comp_linearIsometryEquiv (L p)
  · have ht : t = ![L p (s 0),L p (s 1)] := by
      funext i
      fin_cases i <;> exact hEq _
    have hs' : (![s 0,s 1] : Fin 2 → E.Fiber p) = s := by
      funext i
      fin_cases i <;> rfl
    rw [ht,hDet,hs']
    exact hs.2.1
  · intro z
    have hInner (i : Fin 2) : inner ℂ (t i) z = inner ℂ (s i) ((L p).symm z) := by
      rw [hEq]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (L p).inner_map_map (s i) ((L p).symm z)
    calc
      _ = ∑ i : Fin 2, inner ℂ (s i) ((L p).symm z) • L p (s i) := by
        exact Finset.sum_congr rfl (fun i _ => congrArg₂ (· • ·) (hInner i) (hEq i))
      _ = L p (∑ i : Fin 2, inner ℂ (s i) ((L p).symm z) • s i) := by
        simp only [map_sum,map_smul]
      _ = z := by rw [hs.2.2,LinearIsometryEquiv.apply_symm_apply]

run_cmd recordBoundary "ORIGINAL_SMOOTH_SECTION_GERMS_AND_FIBRE_TRANSPORT"

set_option linter.unusedVariables false in
theorem the_original_native_deck_transport_intertwines_its_frame_connection :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞),
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let Sect := (p : S) → E.Fiber p;
let SmoothOn := fun (O : Set S) (s : Sect) =>
  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s p)) O;
let Smooth := fun (s : Sect) =>
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s p));
(∀ (f : S → ℂ) (s : Sect), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f → Smooth s →
    ∀ (p : S) (v : Vec p),
      A (fun q => f q • s q) p v = f p • A s p v + (mvfderiv (𝓡 4) f p v) • s p) →
∀ (θ : ℝ),
let R := RoundS4CyclicGeometry.sphereRotate θ;
∀ (lift : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
(∀ (p : S) (v w : E.Fiber p), E.determinant (R p) ![lift p v, lift p w] =
    E.determinant p ![v, w]) →
(∀ σ : Sect, Smooth σ → ∃ τ : Sect, Smooth τ ∧
    (∀ p : S, τ (R p) = lift p (σ p)) ∧
    ∀ (p : S) (v : Vec p),
      A τ (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = lift p (A σ p v)) →
let Frame := Fin 2 → Sect;
let Γ := fun (s : Frame) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let deriv := fun (D : S → K) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => mvfderiv (𝓡 4) (fun q : S => D q i j) p v);
∀ (O : Set S) (s : Frame), IsOpen O → (∀ i : Fin 2, SmoothOn O (s i)) →
  (∀ p ∈ O, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
      E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
      ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) →
  let U := O ∩ R ⁻¹' O;
  let D := fun p : S => Matrix.of (fun i j : Fin 2 => inner ℂ (s i (R p)) (lift p (s j p)));
  (∀ i j : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => D p i j) U) ∧
  ∀ p ∈ U, D p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    ∀ v : Vec p, Γ s (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) * D p + deriv D p v =
      D p * Γ s p v := by
  intro E A hA S F K Vec Sect SmoothOn Smooth hC θ R L hDet hTransport
    Frame Γ deriv O s hO hs hsUnit U D
  let I : S4 → S4 := RoundS4CyclicGeometry.sphereRotate (-θ)
  have hLeft : LeftInverse I R := by
    intro p
    change RoundS4CyclicGeometry.sphereRotate (-θ) (RoundS4CyclicGeometry.sphereRotate θ p) = p
    rw [RoundS4CyclicGeometry.sphereRotate_add,neg_add_cancel,RoundS4CyclicGeometry.sphereRotate_zero]
  have hRight : RightInverse I R := by
    intro q
    change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) q) = q
    rw [RoundS4CyclicGeometry.sphereRotate_add,add_neg_cancel,RoundS4CyclicGeometry.sphereRotate_zero]
  have hI : ContMDiff (𝓡 4) (𝓡 4) ∞ I := RoundS4CyclicGeometry.sphereRotate_smooth (-θ)
  have hR : ContMDiff (𝓡 4) (𝓡 4) ∞ R := RoundS4CyclicGeometry.sphereRotate_smooth θ
  let V : Set S4 := I ⁻¹' O
  have hV : IsOpen V := hO.preimage hI.continuous
  let t : Frame := fun j q =>
    cast (congrArg E.Fiber (hRight q)) (L (I q) (s j (I q)))
  have htAt (p : S4) (j : Fin 2) : t j (R p) = L p (s j p) :=
    cast_lift_section (fun x z => L x z) (s j) (hLeft p) (hRight (R p))
  have hgerms (p : S4) (hp : p ∈ O) (j : Fin 2) :
      ∃ σ τ : Sect, Smooth σ ∧ Smooth τ ∧
        (∀ᶠ x in 𝓝 p, σ x = s j x) ∧ (∀ᶠ q in 𝓝 (R p), τ q = t j q) ∧
        ∀ v : Vec p, A τ (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = L p (A σ p v) := by
    obtain ⟨σ,hσ,hgσ⟩ := global_section_germ E O hO (s j) (hs j) p hp
    obtain ⟨τ,hτ,hτAt,hτDer⟩ := hTransport σ hσ
    refine ⟨σ,τ,hσ,hτ,hgσ,?_,hτDer p⟩
    have hIp : Tendsto I (𝓝 (R p)) (𝓝 p) := by
      simpa only [hLeft p] using (hI.continuous.continuousAt (x := R p)).tendsto
    filter_upwards [hIp.eventually hgσ] with q hq
    change τ q = cast (congrArg E.Fiber (hRight q)) (L (I q) (s j (I q)))
    rw [← hq,← hτAt]
    exact (cast_section τ (hRight q)).symm
  have htSmoothAt (p : S4) (hp : p ∈ O) (j : Fin 2) :
      smoothAtSection E (t j) (R p) := by
    obtain ⟨σ,τ,_,hτ,_,hτGerm,_⟩ := hgerms p hp j
    exact smoothAt_of_fibre_germ E hτ.contMDiffAt hτGerm
  have htSmooth (j : Fin 2) : SmoothOn V (t j) := by
    intro q hq
    have h := htSmoothAt (I q) hq j
    rw [hRight q] at h
    exact h.contMDiffWithinAt
  have htUnit (q : S4) (hq : q ∈ V) :
      Orthonormal ℂ (fun i : Fin 2 => t i q) ∧
        E.determinant q (fun i : Fin 2 => t i q) = 1 ∧
        ∀ z : E.Fiber q, (∑ i : Fin 2, inner ℂ (t i q) z • t i q) = z :=
    (hRight q) ▸ (transported_frame_values E L hDet (I q)
      (fun i => s i (I q)) (fun i => t i (R (I q))) (htAt (I q)) (hsUnit (I q) hq))
  have htDer (p : S4) (hp : p ∈ O) (j : Fin 2) (v : Vec p) :
      A (t j) (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = L p (A (s j) p v) := by
    obtain ⟨σ,τ,hσ,hτ,hgσ,hgτ,hAτ⟩ := hgerms p hp j
    have hσs : A σ p = A (s j) p := by
      apply A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hσ.contMDiffAt.mdifferentiableAt (by simp))
        (((hs j).contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)) univ_mem
      exact hgσ
    have hτt : A τ (R p) = A (t j) (R p) := by
      apply A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hτ.contMDiffAt.mdifferentiableAt (by simp))
        ((htSmoothAt p hp j).mdifferentiableAt (by simp)) univ_mem
      exact hgτ
    rw [← hτt,hAτ,hσs]
  have hΓ (p : S4) (hp : p ∈ O) (v : Vec p) :
      Γ t (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = Γ s p v := by
    apply Matrix.ext
    intro i j
    change inner ℂ (t i (R p)) (A (t j) (R p) (mfderiv (𝓡 4) (𝓡 4) R p v)) =
      inner ℂ (s i p) (A (s j) p v)
    rw [htAt,htDer p hp j v]
    exact (L p).inner_map_map _ _
  let g : S4 → Mat := fun q => Matrix.of (fun i j : Fin 2 => inner ℂ (s i q) (t j q))
  let gInv : S4 → Mat := fun q => Matrix.of (fun i j : Fin 2 => inner ℂ (t i q) (s j q))
  have hFrame := (OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
    E A hA hC).2.1 V O t s hV hO htSmooth hs htUnit hsUnit
  have hg (i j : Fin 2) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => g q i j) (V ∩ O) := hFrame.1 i j
  have hIn (p : S4) (hp : p ∈ U) : R p ∈ V ∩ O := by
    refine ⟨?_,hp.2⟩
    change I (R p) ∈ O
    rw [hLeft p]
    exact hp.1
  have hD (p : S4) : D p = g (R p) := by
    apply Matrix.ext
    intro i j
    change inner ℂ (s i (R p)) (L p (s j p)) = inner ℂ (s i (R p)) (t j (R p))
    rw [htAt]
  have hDSmooth (i j : Fin 2) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => D p i j) U := by
    have h := (hg i j).comp hR.contMDiffOn hIn
    refine h.congr (fun p _ => ?_)
    exact congrArg (fun M : Mat => M i j) (hD p)
  refine ⟨hDSmooth,?_⟩
  intro p hp
  have hValues := hFrame.2.2 (R p) (hIn p hp)
  have hSU : g (R p) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := hValues.1
  refine ⟨(hD p).symm ▸ hSU,?_⟩
  intro v
  let w : Vec (R p) := mfderiv (𝓡 4) (𝓡 4) R p v
  have hDder : deriv D p v = deriv g (R p) w := by
    apply Matrix.ext
    intro i j
    change mvfderiv (𝓡 4) (fun q => D q i j) p v =
      mvfderiv (𝓡 4) (fun q => g q i j) (R p) w
    have heq : (fun q => D q i j) = (fun q => g q i j) ∘ R :=
      funext (fun q => congrArg (fun M : Mat => M i j) (hD q))
    rw [heq]
    exact mvfderiv_comp_apply p
      (((hg i j).contMDiffAt ((hV.inter hO).mem_nhds (hIn p hp))).mdifferentiableAt (by simp))
      (hR.contMDiffAt.mdifferentiableAt (by simp)) v
  have hInv : gInv (R p) * g (R p) = 1 := hValues.2.2.2.1
  have hB804 : Γ s (R p) w = g (R p) * Γ t (R p) w * gInv (R p) -
      deriv g (R p) w * gInv (R p) := hValues.2.2.2.2 w
  have hWeighted : Γ s (R p) w * g (R p) =
      g (R p) * Γ t (R p) w - deriv g (R p) w := by
    have h := congrArg (fun M : Mat => M * g (R p)) hB804
    simpa only [sub_mul,mul_assoc,hInv,mul_one] using h
  change Γ s (R p) w * D p + deriv D p v = D p * Γ s p v
  rw [hD p,hDder,hWeighted,sub_add_cancel,hΓ p hp.1 v]

run_cmd recordBoundary "SAME_ORIGINAL_DECK_CONNECTION_LAW"

end KnotHolonomy.ProofExecution20261113.OriginalNativeDeckTransportIntertwinesItsFrameConnection
