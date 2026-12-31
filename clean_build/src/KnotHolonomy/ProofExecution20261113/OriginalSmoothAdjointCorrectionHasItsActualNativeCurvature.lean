import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

noncomputable section
open Set Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold InnerProductSpace ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature

universe u

def ExpectedSameSmoothAdjointCorrectionHasItsActualNativeCurvature : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let D := S.nativeAdjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      ∃ (A : ASDConfiguration.SmoothSU2Connection E)
        (Fref B : ASDClosedGraph.TwoForm E),
        let A0 := ASDAdjoint.addToConnection E Aref a
        A.val.val = A0 ∧
        ASDClosedGraph.CurvatureRepresents E Aref Fref ∧
        ASDClosedGraph.CurvatureRepresents E A0 B ∧
        (∀ B' : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E A0 B' → B' = B) ∧
        (∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
          ASDConfiguration.SmoothVectorField X →
          ASDConfiguration.SmoothVectorField Y →
          ASDAdjoint.SmoothOriginalSection E s → ∀ q : ASDGeometry.Complement G,
            let tX := a q ![X q]
            let tY := a q ![Y q]
            let dt := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![X q,Y q] -
              CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![Y q,X q]
            ASDAdjoint.AdjointFiber.toEnd _ (B q ![X q,Y q]) (s q) =
              ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![X q,Y q]) (s q) +
                ASDAdjoint.AdjointFiber.toEnd _ dt (s q) +
                ASDAdjoint.AdjointFiber.toEnd _ tX (ASDAdjoint.AdjointFiber.toEnd _ tY (s q)) -
                ASDAdjoint.AdjointFiber.toEnd _ tY (ASDAdjoint.AdjointFiber.toEnd _ tX (s q)))


open Function Filter
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDSectors
open scoped BigOperators Bundle Matrix

open private originalFiberSmooth
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private original_reference_has_its_curvature curvature_unique
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

section Correction

set_option linter.style.haveILetI false

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

/-- The corrected covariant derivative is smooth as a section of the Hom bundle. -/
private theorem correctedNativeSmooth (J : ASDAdjoint.Geometry E) (A : E.SmoothConnection) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a : ASDAdjoint.CovariantTensor E 1), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      CovariantDerivative.ContMDiffCovariantDerivative (ASDAdjoint.addToConnection E A.val a) ∞ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := originalFiberSmooth E
  intro a ha
  constructor
  constructor
  intro s hs
  change ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] SU2Model)) ∞
    (fun x => (⟨x, A.val s x + ASDAdjoint.adjointOneForm E a x (s x)⟩ :
      TotalSpace (Model 4 →L[ℝ] SU2Model) (fun y => TangentSpace (𝓡 4) y →L[ℝ] E.Fiber y))) univ
  apply ContMDiffOn.add_section (A.property.contMDiff.contMDiff (σ := s) hs)
  intro q _
  apply ContMDiffAt.contMDiffWithinAt
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  let t := trivializationAt (Model 4) (TangentSpace (𝓡 4)) q
  let e := trivializationAt SU2Model E.Fiber q
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let v (i : Fin 4) (x : ASDGeometry.Complement G) := t.symmL ℝ x (b i)
  let f (x : ASDGeometry.Complement G) : Model 4 →L[ℝ] SU2Model :=
    ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4)) SU2Model E.Fiber
      q x q x (ASDAdjoint.adjointOneForm E a x (s x))
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model) ∞ f q
  have htq : q ∈ t.baseSet := mem_baseSet_trivializationAt _ _ q
  have heq : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ q
  have hs' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model E.Fiber)) t.baseSet := by
    apply ContMDiffOn.mono _ (subset_univ _)
    simpa using hs
  have hv (i : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, v i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) t.baseSet := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (t.contMDiffAt_section_iff (IB := 𝓡 4) hx).mpr
    apply (contMDiffAt_const (c := b i)).congr_of_eventuallyEq
    filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    change (t ⟨y, t.symmL ℝ y (b i)⟩).2 = b i
    rw [← t.continuousLinearMapAt_apply_of_mem ℝ hy]
    exact t.continuousLinearMapAt_symmL hy (b i)
  have hf (i : Fin 4) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun x => f x (b i)) q := by
    have hEval := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J a ha
      t.baseSet t.open_baseSet (fun _ : Fin 1 => v i) (fun _ => hv i)
    have hApply := (J.inclusion_smooth.comp_contMDiffOn hEval).clm_bundle_apply hs'
    have hAt := (hApply q htq).contMDiffAt (t.open_baseSet.mem_nhds htq)
    rw [Bundle.contMDiffAt_section] at hAt
    apply hAt.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds heq] with x hx
    change f x (b i) =
      (e ⟨x, ASDAdjoint.AdjointFiber.toEnd _ (a x (fun _ => v i x)) (s x)⟩).2
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx]
    change e.continuousLinearMapAt ℝ x (ASDAdjoint.adjointOneForm E a x (s x) (v i x)) = _
    exact congrArg (e.continuousLinearMapAt ℝ x)
      (add_left_cancel (ASDAdjoint.addToConnection_apply E A.val a s x (v i x)))
  let op (i : Fin 4) : SU2Model →L[ℝ] (Model 4 →L[ℝ] SU2Model) :=
    ContinuousLinearMap.smulRightL ℝ (Model 4) SU2Model (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hop (i : Fin 4) : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model) ∞
      (fun x => op i (f x (b i))) q :=
    (op i).contDiff.contMDiff.contMDiffAt.comp q (hf i)
  have hsum : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model) ∞
      (fun x => ∑ i : Fin 4, op i (f x (b i))) q := by
    exact contMDiffAt_finsetSum (fun i _ => hop i)
  convert hsum using 1
  funext x
  apply ContinuousLinearMap.ext
  intro w
  simp only [sum_apply]
  change f x w = ∑ i : Fin 4, w i • f x (b i)
  simpa [map_sum, map_smul, b] using
    (congrArg (f x) (b.toBasis.sum_repr w)).symm

private theorem determinant_add_left (q : ASDGeometry.Complement G) (x y z : E.Fiber q) :
    E.Determinant q (x + y) z = E.Determinant q x z + E.Determinant q y z := by
  letI := G.ambientCharts
  let Ω := (E.bundle.determinant q.val).toAlternatingMap
  have h := Ω.map_update_add ![x, z] (0 : Fin 2) x y
  have hupdate (w : E.Fiber q) : Function.update ![x, z] 0 w = ![w, z] := by
    funext i
    fin_cases i <;> simp
  change Ω ![x + y, z] = Ω ![x, z] + Ω ![y, z]
  simpa [hupdate] using h

private theorem determinant_add_right (q : ASDGeometry.Complement G) (x y z : E.Fiber q) :
    E.Determinant q x (y + z) = E.Determinant q x y + E.Determinant q x z := by
  letI := G.ambientCharts
  let Ω := (E.bundle.determinant q.val).toAlternatingMap
  have h := Ω.map_update_add ![x, y] (1 : Fin 2) y z
  have hupdate (w : E.Fiber q) : Function.update ![x, y] 1 w = ![x, w] := by
    funext i
    fin_cases i <;> simp
  change Ω ![x, y + z] = Ω ![x, y] + Ω ![x, z]
  simpa [hupdate] using h

/-- In the actual complex fiber, a traceless correction acts trivially on its determinant. -/
private theorem determinant_adjoint_cancels (q : ASDGeometry.Complement G)
    (r : ASDAdjoint.Fiber E q) (x y : E.Fiber q) :
    E.Determinant q (ASDAdjoint.AdjointFiber.toEnd _ r x) y +
      E.Determinant q x (ASDAdjoint.AdjointFiber.toEnd _ r y) = 0 := by
  letI := G.ambientCharts
  let e := trivializationAt SU2Model E.Fiber q
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ q
  let U := e.continuousLinearEquivAt ℂ q he
  let b : Module.Basis (Fin 2) ℂ (E.Fiber q) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map U.symm.toLinearEquiv
  let L := (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) r).toLinearMap
  let M := LinearMap.toMatrix b b L
  let Ω := (E.bundle.determinant q.val).toAlternatingMap
  have htr : LinearMap.trace ℂ (E.Fiber q) L = 0 := r.property.2
  have hdiag : M 0 0 + M 1 1 = 0 := by
    simpa [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fin.sum_univ_two, M] using htr
  have hL (z : E.Fiber q) (i : Fin 2) :
      b.repr (L z) i = M i 0 * b.repr z 0 + M i 1 * b.repr z 1 := by
    have h := congrFun (LinearMap.toMatrix_mulVec_repr b b L z) i
    exact (show M i 0 * b.repr z 0 + M i 1 * b.repr z 1 = b.repr (L z) i by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M] using h).symm
  have hΩ (v w : E.Fiber q) : E.Determinant q v w =
      Ω b * (b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0) := by
    change Ω ![v,w] = _
    have hdet : b.det ![v,w] = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hread := congrArg (fun f : E.Fiber q [⋀^Fin 2]→ₗ[ℂ] ℂ => f ![v,w])
      (Ω.eq_smul_basis_det b)
    exact hread.trans (congrArg (fun value => Ω b * value) hdet)
  change E.Determinant q (L x) y + E.Determinant q x (L y) = 0
  simp only [hΩ, hL]
  calc
    _ = (M 0 0 + M 1 1) * (Ω b * (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0)) := by ring
    _ = 0 := by simp [hdiag]

private theorem correctedSmoothSU2 (J : ASDAdjoint.Geometry E)
    (A : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a : ASDAdjoint.CovariantTensor E 1), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      ∃ A' : ASDConfiguration.SmoothSU2Connection E, A'.val.val = ASDAdjoint.addToConnection E A.val.val a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a ha
  let A' : E.SmoothConnection := ⟨ASDAdjoint.addToConnection E A.val.val a, correctedNativeSmooth E J A.val a ha⟩
  refine ⟨⟨A', ?_, ?_, ?_⟩, rfl⟩
  · intro f s hf hs q v
    change ASDAdjoint.addToConnection E A.val.val a (fun p => f p • s p) q v =
      f q • ASDAdjoint.addToConnection E A.val.val a s q v + (mvfderiv (𝓡 4) f q v) • s q
    simp only [ASDAdjoint.addToConnection_apply, A.property.1 f s hf hs q v, map_smul, smul_add]
    abel
  · intro s t hs ht q v
    change mvfderiv (𝓡 4) (fun p => E.Hermitian p (s p) (t p)) q v =
      E.Hermitian q (ASDAdjoint.addToConnection E A.val.val a s q v) (t q) +
        E.Hermitian q (s q) (ASDAdjoint.addToConnection E A.val.val a t q v)
    let r := a q (fun _ => v)
    let L := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) r
    have hskew : L.adjoint = -L := r.property.1
    have hc := ContinuousLinearMap.adjoint_inner_right L (s q) (t q)
    rw [hskew, neg_apply, inner_neg_right] at hc
    rw [A.property.2.1 s t hs ht q v]
    simp only [ASDAdjoint.addToConnection_apply, FramedSU2Bundle.Hermitian, inner_add_left, inner_add_right]
    change _ = inner ℂ (A.val.val s q v) (t q) + inner ℂ (L (s q)) (t q) +
      (inner ℂ (s q) (A.val.val t q v) + inner ℂ (s q) (L (t q)))
    rw [← hc]
    abel
  · intro s t hs ht q v
    change mvfderiv (𝓡 4) (fun p => E.Determinant p (s p) (t p)) q v =
      E.Determinant q (ASDAdjoint.addToConnection E A.val.val a s q v) (t q) +
        E.Determinant q (s q) (ASDAdjoint.addToConnection E A.val.val a t q v)
    rw [A.property.2.2 s t hs ht q v]
    simp only [ASDAdjoint.addToConnection_apply, determinant_add_left, determinant_add_right]
    have hc := determinant_adjoint_cancels E q (a q (fun _ => v)) (s q) (t q)
    rw [add_eq_zero_iff_eq_neg] at hc
    rw [hc]
    abel
end Correction

set_option linter.style.haveILetI false in
theorem the_same_smooth_adjoint_correction_has_its_actual_native_curvature :
    ExpectedSameSmoothAdjointCorrectionHasItsActualNativeCurvature.{u} := by
  intro K disk nu omega S
  dsimp only
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro a ha
  obtain ⟨A, hA⟩ := correctedSmoothSU2 S.bundle S.adjoint S.reference a ha
  obtain ⟨B, hB⟩ := original_reference_has_its_curvature S.bundle A
  rw [hA] at hB
  obtain ⟨Fref, hFref, _, hAction⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  refine ⟨A, Fref, B, hA, hFref, hB, ?_, ?_⟩
  · intro B' hB'
    exact curvature_unique S.bundle _ B' B hB' hB
  · intro X Y s hX hY hs q
    exact (hB X Y s hX hY hs q).symm.trans (hAction a ha X Y s hX hY hs q)

end KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
