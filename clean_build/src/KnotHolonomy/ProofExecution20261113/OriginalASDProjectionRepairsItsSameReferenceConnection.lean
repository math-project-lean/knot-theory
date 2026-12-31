import KnotHolonomy.FullContracts20261013.ASDSetup

noncomputable section

open Set Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDProjectionRepairsItsSameReferenceConnection

universe u

def ExpectedProjectionCommutatorCorrection : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [CompleteSpace V] (P X : V →L[ℂ] V),
    P.adjoint = P → P.comp P = P → X.adjoint = X → X.comp P + P.comp X = X →
    let B := P.comp X - X.comp P
    B.adjoint = -B ∧ LinearMap.trace ℂ V B.toLinearMap = 0 ∧
      B.comp P - P.comp B = -X ∧
      ∀ x, B x = (2 : ℂ) • P (X x) - X x

def ExpectedSameNativeProjectionConnectionCorrection : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Aref := S.reference.val.val
    ∀ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] (E.Fiber q →L[ℂ] E.Fiber q)),
      (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) →
      (∀ q v, (X q v).adjoint = X q v ∧ (X q v).comp (P q) + (P q).comp (X q v) = X q v) →
      (∀ (s : ASDAdjoint.OriginalSection E), ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, Aref (fun x => P x (s x)) q v - P q (Aref s q v) = X q v (s q)) →
      ∃ a0 : ASDAdjoint.CovariantTensor E 1,
        (∀ q v, ASDAdjoint.AdjointFiber.toEnd _ (a0 q (fun _ => v)) =
          (P q).comp (X q v) - (X q v).comp (P q)) ∧
        let A0 := ASDAdjoint.addToConnection E Aref a0
        (∀ (s : ASDAdjoint.OriginalSection E), ASDAdjoint.SmoothOriginalSection E s →
          ∀ q v, A0 (fun x => P x (s x)) q v = P q (A0 s q v)) ∧
        (∀ q, (∀ v, X q v = 0) → a0 q = 0 ∧
          ∀ (s : ASDAdjoint.OriginalSection E) v, A0 s q v = Aref s q v)


/-- The commutator of the same self-adjoint projection with its tangent derivative. -/
theorem the_projection_commutator_corrects_its_same_endomorphisms :
    ExpectedProjectionCommutatorCorrection.{u} := by
  intro V _ _ _ _ P X hP hPP hX hPX
  dsimp only
  have hProject (x : V) : P (P x) = P x :=
    congrArg (fun f : V →L[ℂ] V => f x) hPP
  have hDerivative (x : V) : X (P x) + P (X x) = X x :=
    congrArg (fun f : V →L[ℂ] V => f x) hPX
  have hDiagonal (x : V) : P (X (P x)) = 0 := by
    have h := congrArg (fun y : V => P y) (hDerivative x)
    rw [map_add, hProject] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hP, hX]
    abel
  · rw [ContinuousLinearMap.toLinearMap_sub, map_sub, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm', sub_self]
  · apply ContinuousLinearMap.ext
    intro x
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      neg_apply, map_sub, hProject, hDiagonal, zero_sub, sub_zero]
    calc
      -X (P x) - P (X x) = -(X (P x) + P (X x)) := by abel
      _ = -X x := congrArg Neg.neg (hDerivative x)
  · intro x
    change P (X x) - X (P x) = (2 : ℂ) • P (X x) - X x
    rw [two_smul]
    calc
      P (X x) - X (P x) = P (X x) + P (X x) - (X (P x) + P (X x)) := by abel
      _ = _ := by rw [hDerivative]

/-- The same commutator, with its target restricted to the native real adjoint submodule. -/
private def projectionCorrectionLinear {V : Type u} {T : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
    [AddCommGroup T] [Module ℝ T]
    (P : V →L[ℂ] V) (X : T → (V →L[ℂ] V))
    (hAdd : ∀ v w, X (v + w) = X v + X w)
    (hScale : ∀ (r : ℝ) v, X (r • v) = (r : ℂ) • X v)
    (hP : P.adjoint = P ∧ P.comp P = P)
    (hX : ∀ v, (X v).adjoint = X v ∧ (X v).comp P + P.comp (X v) = X v) :
    T →ₗ[ℝ] ASDAdjoint.AdjointFiber V :=
  let commutator : T →ₗ[ℝ] (V →L[ℂ] V) :=
    { toFun := fun v => P.comp (X v) - (X v).comp P
      map_add' := by
        intro v w
        apply ContinuousLinearMap.ext
        intro x
        change P ((X (v + w)) x) - (X (v + w)) (P x) =
          (P ((X v) x) - (X v) (P x)) + (P ((X w) x) - (X w) (P x))
        rw [hAdd]
        simp only [add_apply, map_add]
        abel
      map_smul' := by
        intro r v
        apply ContinuousLinearMap.ext
        intro x
        change P ((X (r • v)) x) - (X (r • v)) (P x) =
          r • (P ((X v) x) - (X v) (P x))
        rw [hScale]
        simp only [smul_apply, map_smul, ← smul_sub]
        exact IsScalarTower.algebraMap_smul ℂ r _ }
  let asFrobenius : (V →L[ℂ] V) →L[ℝ] ASDAdjoint.FrobeniusEnd V :=
    ContinuousLinearMap.restrictScalars ℝ (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm.toContinuousLinearMap
  (asFrobenius.toLinearMap.comp commutator).codRestrict (ASDAdjoint.adjointSubmodule V) fun v => by
    have h := the_projection_commutator_corrects_its_same_endomorphisms V P (X v)
      hP.1 hP.2 (hX v).1 (hX v).2
    exact ⟨h.1, h.2.1⟩

/-- The actual reference connection corrected on the same original fiber. -/
theorem the_same_reference_connection_preserves_the_original_projection :
    ExpectedSameNativeProjectionConnectionCorrection.{u} := by
  unfold ExpectedSameNativeProjectionConnectionCorrection
  intro K disk ν omega S G E Aref P X hP hX hReference
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hScale (q : ASDGeometry.Complement G) (r : ℝ) (v : TangentSpace (𝓡 4) q) :
      X q (r • v) = (r : ℂ) • X q v := by
    rw [map_smul (X q)]
    exact (IsScalarTower.algebraMap_smul ℂ r (X q v)).symm
  let a0 : ASDAdjoint.CovariantTensor E 1 := fun q =>
    ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) q)
      (ASDAdjoint.Fiber E q) (0 : Fin 1) <|
      (projectionCorrectionLinear (T := TangentSpace (𝓡 4) q) (P q)
        (fun v => X q v) (map_add (X q)) (hScale q) (hP q) (hX q)).toContinuousLinearMap
  have hRead (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
      ASDAdjoint.AdjointFiber.toEnd _ (a0 q (fun _ => v)) =
        (P q).comp (X q v) - (X q v).comp (P q) := rfl
  refine ⟨a0, hRead, ?_, ?_⟩
  · intro s hs q v
    simp only [ASDAdjoint.addToConnection_apply, hRead, map_add]
    let B := (P q).comp (X q v) - (X q v).comp (P q)
    have hCorrection := the_projection_commutator_corrects_its_same_endomorphisms
      (E.Fiber q) (P q) (X q v) (hP q).1 (hP q).2 (hX q v).1 (hX q v).2
    have hCancel : B (P q (s q)) - P q (B (s q)) = -(X q v (s q)) :=
      congrArg (fun f : E.Fiber q →L[ℂ] E.Fiber q => f (s q)) hCorrection.2.2.1
    apply sub_eq_zero.mp
    calc
      _ = (Aref (fun x => P x (s x)) q v - P q (Aref s q v)) +
          (B (P q (s q)) - P q (B (s q))) := by
        change (Aref (fun x => P x (s x)) q v + B (P q (s q))) -
            (P q (Aref s q v) + P q (B (s q))) = _
        abel
      _ = 0 := by rw [hReference s hs q v, hCancel, add_neg_cancel]
  · intro q hZero
    have hZeroB (v : TangentSpace (𝓡 4) q) :
        (P q).comp (X q v) - (X q v).comp (P q) = 0 := by
      simp [hZero v]
    refine ⟨?_, ?_⟩
    · apply ContinuousMultilinearMap.ext
      intro w
      apply Subtype.ext
      change ASDAdjoint.AdjointFiber.toEnd _ (a0 q w) = 0
      have hw : (fun _ : Fin 1 => w 0) = w := by
        funext i
        rw [Subsingleton.elim i 0]
      rw [← hw, hRead, hZeroB]
    · intro s v
      rw [ASDAdjoint.addToConnection_apply, hRead, hZeroB]
      simp only [zero_apply, add_zero]
      rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDProjectionRepairsItsSameReferenceConnection
