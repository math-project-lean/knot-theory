import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointSecondAction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actualOriginal_covariant_sub
    (s t : OriginalSection S.bundle)
    (hs : SmoothOriginalSection S.bundle s) (ht : SmoothOriginalSection S.bundle t)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ v : TangentSpace (𝓡 4) q,
      S.reference.val.val (s-t) q v = S.reference.val.val s q v-S.reference.val.val t q v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := NativeCurvatureUniqueness.originalSmoothBundle S.bundle
  intro v
  have hs' := (hs q).mdifferentiableAt (by simp)
  have ht' := (ht q).mdifferentiableAt (by simp)
  have hsub := mdifferentiableAt_sub_section hs' ht'
  have hA := S.reference.val.val.isCovariantDerivativeOnUniv.add
    (σ := s-t) (σ' := t) (x := q) hsub ht' (Set.mem_univ q)
  rw [sub_add_cancel] at hA
  have hv := congrArg (fun L => L v) hA
  change S.reference.val.val s q v =
    S.reference.val.val (s-t) q v+S.reference.val.val t q v at hv
  exact eq_sub_iff_add_eq.mpr hv.symm

theorem actualAdjoint_second_action
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (X Y : ASDConfiguration.VectorField (G := S.completion))
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    AdjointFiber.toEnd _
      (S.nativeAdjoint.val (fun p => S.nativeAdjoint.val T p (Y p)) q (X q)) (s q) =
      S.reference.val.val (fun p => S.reference.val.val
        (fun r => AdjointFiber.toEnd _ (T r) (s r)) p (Y p)) q (X q) -
      S.reference.val.val (fun p => AdjointFiber.toEnd _ (T p)
        (S.reference.val.val s p (Y p))) q (X q) -
      S.reference.val.val (fun p => AdjointFiber.toEnd _ (T p)
        (S.reference.val.val s p (X p))) q (Y q) +
      AdjointFiber.toEnd _ (T q)
        (S.reference.val.val (fun p => S.reference.val.val s p (X p)) q (Y q)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI := NativeCurvatureUniqueness.originalSmoothBundle S.bundle
  let DY : Section S.bundle := fun p => S.nativeAdjoint.val T p (Y p)
  let AsX : OriginalSection S.bundle := fun p => S.reference.val.val s p (X p)
  let AsY : OriginalSection S.bundle := fun p => S.reference.val.val s p (Y p)
  let Ts : OriginalSection S.bundle := fun p => AdjointFiber.toEnd _ (T p) (s p)
  have hDY : SmoothSection S.bundle S.adjoint DY :=
    actualAdjoint_contraction_smooth S T hT Y hY
  have hAsX : SmoothOriginalSection S.bundle AsX := actualOriginal_contraction_smooth S s hs X hX
  have hAsY : SmoothOriginalSection S.bundle AsY := actualOriginal_contraction_smooth S s hs Y hY
  have hTs : SmoothOriginalSection S.bundle Ts := actualAdjoint_action_smooth S T hT s hs
  have hATs : SmoothOriginalSection S.bundle
      (fun p => S.reference.val.val Ts p (Y p)) := actualOriginal_contraction_smooth S Ts hTs Y hY
  have hTAsY : SmoothOriginalSection S.bundle
      (fun p => AdjointFiber.toEnd _ (T p) (AsY p)) := actualAdjoint_action_smooth S T hT AsY hAsY
  have he : (fun p => AdjointFiber.toEnd _ (DY p) (s p)) =
      (fun p => S.reference.val.val Ts p (Y p)) -
      (fun p => AdjointFiber.toEnd _ (T p) (AsY p)) := by
    funext p
    exact S.nativeAdjoint.property.2 T s hT hs p (Y p)
  have ho := S.nativeAdjoint.property.2 DY s hDY hs q (X q)
  dsimp only [derivativeAction] at ho
  change AdjointFiber.toEnd _ (S.nativeAdjoint.val DY q (X q)) (s q) = _
  rw [ho,he]
  rw [actualOriginal_covariant_sub S _ _ hATs hTAsY q (X q)]
  have hi := S.nativeAdjoint.property.2 T AsX hT hAsX q (Y q)
  dsimp only [derivativeAction] at hi
  change AdjointFiber.toEnd _ (DY q) (AsX q) = _ at hi
  change S.reference.val.val (fun p => S.reference.val.val Ts p (Y p)) q (X q) -
      S.reference.val.val (fun p => AdjointFiber.toEnd _ (T p) (AsY p)) q (X q) -
      AdjointFiber.toEnd _ (DY q) (AsX q) = _
  rw [hi]
  dsimp only [Ts,AsX,AsY]
  abel

def actualFundamentalCartan
    (X Y : ASDConfiguration.VectorField (G := S.completion))
    (s : OriginalSection S.bundle) (q : ASDGeometry.Complement S.completion) : S.bundle.Fiber q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := NativeCurvatureUniqueness.originalSmoothBundle S.bundle
  exact S.reference.val.val (fun p => S.reference.val.val s p (Y p)) q (X q) -
    S.reference.val.val (fun p => S.reference.val.val s p (X p)) q (Y q) -
    S.reference.val.val s q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)

def actualAdjointCartan
    (X Y : ASDConfiguration.VectorField (G := S.completion))
    (T : Section S.bundle) (q : ASDGeometry.Complement S.completion) : Fiber S.bundle q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact S.nativeAdjoint.val (fun p => S.nativeAdjoint.val T p (Y p)) q (X q) -
    S.nativeAdjoint.val (fun p => S.nativeAdjoint.val T p (X p)) q (Y q) -
    S.nativeAdjoint.val T q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)

theorem actualAdjointCartan_commutator
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (X Y : ASDConfiguration.VectorField (G := S.completion))
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (q : ASDGeometry.Complement S.completion) :
    AdjointFiber.toEnd _ (actualAdjointCartan S X Y T q) (s q) =
      actualFundamentalCartan S X Y (fun p => AdjointFiber.toEnd _ (T p) (s p)) q -
      AdjointFiber.toEnd _ (T q) (actualFundamentalCartan S X Y s q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  change AdjointFiber.toEnd _
      (S.nativeAdjoint.val (fun p => S.nativeAdjoint.val T p (Y p)) q (X q)) (s q) -
    AdjointFiber.toEnd _
      (S.nativeAdjoint.val (fun p => S.nativeAdjoint.val T p (X p)) q (Y q)) (s q) -
    AdjointFiber.toEnd _
      (S.nativeAdjoint.val T q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) (s q) = _
  rw [actualAdjoint_second_action S T hT X Y hX hY s hs q,
    actualAdjoint_second_action S T hT Y X hY hX s hs q,
    S.nativeAdjoint.property.2 T s hT hs q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)]
  simp only [derivativeAction,actualFundamentalCartan,map_sub]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan.actualOriginal_covariant_sub
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan.actualAdjoint_second_action
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan.actualAdjointCartan_commutator
