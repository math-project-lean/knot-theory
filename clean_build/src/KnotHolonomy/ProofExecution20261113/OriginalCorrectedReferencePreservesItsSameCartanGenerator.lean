import KnotHolonomy.ProofExecution20261113.OriginalASDProjectionRepairsItsSameReferenceConnection

noncomputable section
open Set Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold InnerProductSpace ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferencePreservesItsSameCartanGenerator

universe u

def ExpectedActualCartanGeneratorOfProjection : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [CompleteSpace V] (P : V →L[ℂ] V),
    P.adjoint = P → P.comp P = P →
    Module.finrank ℂ V = 2 → LinearMap.trace ℂ V P.toLinearMap = 1 →
    let J := Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ V)
    J.adjoint = -J ∧ LinearMap.trace ℂ V J.toLinearMap = 0 ∧
      J.comp J = -(ContinuousLinearMap.id ℂ V) ∧ J ≠ 0

def ExpectedSameCorrectedReferenceCartanGenerator : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Aref := S.reference.val.val
    ∀ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] (E.Fiber q →L[ℂ] E.Fiber q)),
      (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) →
      (∀ q, Module.finrank ℂ (E.Fiber q) = 2 ∧ LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap = 1) →
      (∀ q v, (X q v).adjoint = X q v ∧ (X q v).comp (P q) + (P q).comp (X q v) = X q v) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => P q (s q))) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, Aref (fun x => P x (s x)) q v - P q (Aref s q v) = X q v (s q)) →
      let J := fun q : ASDGeometry.Complement G =>
        Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
      ∃ a0 : ASDAdjoint.CovariantTensor E 1,
        let A0 := ASDAdjoint.addToConnection E Aref a0
        (∀ q v, ASDAdjoint.AdjointFiber.toEnd _ (a0 q (fun _ => v)) =
          (P q).comp (X q v) - (X q v).comp (P q)) ∧
        (∀ q, (J q).adjoint = -(J q) ∧ LinearMap.trace ℂ (E.Fiber q) (J q).toLinearMap = 0 ∧
          (J q).comp (J q) = -(ContinuousLinearMap.id ℂ (E.Fiber q)) ∧ J q ≠ 0) ∧
        (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
          ∀ q v, A0 (fun p => J p (s p)) q v = J q (A0 s q v)) ∧
        (∀ q, (∀ v, X q v = 0) → a0 q = 0 ∧
          ∀ (s : ASDAdjoint.OriginalSection E) v, A0 s q v = Aref s q v)


/-- The actual Cartan generator determined by the prescribed orthogonal projection. -/
theorem the_actual_cartan_generator_of_projection :
    ExpectedActualCartanGeneratorOfProjection.{u} := by
  intro V _ _ _ _ P hSelf hProj hDim hTrace
  let B := (2 : ℂ) • P - ContinuousLinearMap.id ℂ V
  let J := Complex.I • B
  change J.adjoint = -J ∧ LinearMap.trace ℂ V J.toLinearMap = 0 ∧
    J.comp J = -(ContinuousLinearMap.id ℂ V) ∧ J ≠ 0
  have hB : B.comp B = ContinuousLinearMap.id ℂ V := by
    ext x
    have hPP : P (P x) = P x := DFunLike.congr_fun hProj x
    change (2 : ℂ) • P ((2 : ℂ) • P x - x) - ((2 : ℂ) • P x - x) = x
    rw [map_sub, map_smul, hPP]
    simp only [two_smul]
    abel
  have hSquared : J.comp J = -(ContinuousLinearMap.id ℂ V) := by
    ext x
    change Complex.I • B (Complex.I • B x) = -x
    rw [map_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    exact congrArg Neg.neg (DFunLike.congr_fun hB x)
  refine ⟨?_, ?_, hSquared, ?_⟩
  · simp [J, B, map_smulₛₗ, hSelf, two_smul, neg_smul]
  · change LinearMap.trace ℂ V
      (Complex.I • ((2 : ℂ) • P.toLinearMap - LinearMap.id)) = 0
    rw [map_smul, map_sub, map_smul, LinearMap.trace_id, hTrace, hDim]
    norm_num
  · intro hZero
    let _ : Nontrivial V := Module.nontrivial_of_finrank_pos (hDim ▸ Nat.zero_lt_two)
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hx' : J (J x) = -x := DFunLike.congr_fun hSquared x
    simp [hZero, hx] at hx'

/-- The same corrected native reference connection preserves the same generator. -/
theorem the_same_corrected_reference_connection_preserves_its_cartan_generator :
    ExpectedSameCorrectedReferenceCartanGenerator.{u} := by
  classical
  intro K disk nu omega S
  let G := S.completion
  let E := S.bundle
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let Aref := S.reference.val.val
  change ∀ _ _, _ → _ → _ → _ → _ → _
  intro P X hProj hRank hX hSmooth hDiff
  obtain ⟨a0, hForm, hPreserve, hZero⟩ :=
    OriginalASDProjectionRepairsItsSameReferenceConnection.the_same_reference_connection_preserves_the_original_projection
      S P X hProj hX hDiff
  let A0 := ASDAdjoint.addToConnection E Aref a0
  let J := fun q : ASDGeometry.Complement G =>
    Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
  refine ⟨a0, hForm, ?_, ?_, hZero⟩
  · intro q
    exact the_actual_cartan_generator_of_projection (E.Fiber q) (P q)
      (hProj q).1 (hProj q).2 (hRank q).1 (hRank q).2
  · intro s hs q v
    change A0 (fun p => J p (s p)) q v = J q (A0 s q v)
    have hConst (c : ℂ) (t : ASDAdjoint.OriginalSection E)
        (ht : ASDAdjoint.SmoothOriginalSection E t) :
        A0 (fun p => c • t p) q v = c • A0 t q v := by
      have hLeibniz := S.reference.property.1
      unfold ASDConfiguration.ComplexLeibniz at hLeibniz
      have hRef := hLeibniz (fun _ => c) t contMDiff_const ht q v
      rw [mvfderiv_const] at hRef
      change ASDAdjoint.addToConnection E Aref a0 (fun p => c • t p) q v =
        c • ASDAdjoint.addToConnection E Aref a0 t q v
      rw [ASDAdjoint.addToConnection_apply, ASDAdjoint.addToConnection_apply]
      have hRef' : Aref (fun p => c • t p) q v = c • Aref t q v := by
        simpa only [zero_apply, zero_smul, add_zero] using hRef
      rw [hRef', map_smul, smul_add]
    let ps : ASDAdjoint.OriginalSection E := fun p => P p (s p)
    let t : ASDAdjoint.OriginalSection E := (ps + ps) - s
    have hPs : ASDAdjoint.SmoothOriginalSection E ps := hSmooth s hs
    have ht : ASDAdjoint.SmoothOriginalSection E t := by
      unfold ASDAdjoint.SmoothOriginalSection at hPs hs ⊢
      exact (hPs.add_section hPs).sub_section hs
    have hAdd (f g : ASDAdjoint.OriginalSection E)
        (hf : ASDAdjoint.SmoothOriginalSection E f)
        (hg : ASDAdjoint.SmoothOriginalSection E g) :
        A0 (f + g) q v = A0 f q v + A0 g q v := by
      unfold ASDAdjoint.SmoothOriginalSection at hf hg
      have h := A0.isCovariantDerivativeOnUniv.add
        (hf.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 4)
          ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
          (fun p => (⟨p, f p⟩ : TotalSpace ASDSectors.SU2Model E.Fiber)) q)
        (hg.mdifferentiableAt (by simp))
      exact DFunLike.congr_fun h v
    have hPlus : t + s = ps + ps := sub_add_cancel _ _
    have htValue : A0 t q v = (2 : ℂ) • P q (A0 s q v) - A0 s q v := by
      apply eq_sub_of_add_eq
      rw [← hAdd t s ht hs, hPlus, hAdd ps ps hPs hPs, two_smul]
      have hPres : A0 ps q v = P q (A0 s q v) := hPreserve s hs q v
      rw [hPres]
    have hJs : (fun p => J p (s p)) = fun p => Complex.I • t p := by
      funext p
      change Complex.I • ((2 : ℂ) • P p (s p) - s p) =
        Complex.I • (P p (s p) + P p (s p) - s p)
      rw [two_smul]
    rw [hJs, hConst Complex.I t ht, htValue]
    rfl


end KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferencePreservesItsSameCartanGenerator
