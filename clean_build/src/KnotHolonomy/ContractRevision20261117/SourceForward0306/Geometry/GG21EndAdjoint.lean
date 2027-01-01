import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndFrameConnection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndFrameRegularity NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeCovariantCalculus NativeCurvatureUniqueness PositiveWeightSupply
open GG13EndFrameTests GG13AdjointCartan
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)
/-- Literal conjugation in the retained rank-two end trivialization,
evaluated on one fixed model vector. It is used only on the actual end. -/
def nativeEndAdjointValue (side : Bool) (q : ASDGeometry.Complement G)
    (A : Fiber E q) (v : SU2Model) : SU2Model :=
  ASDReference.endCoefficient E side q
    (AdjointFiber.toEnd _ A ((endTrivialization E side).symm q v))

def nativeEndAdjointColumn (side : Bool) (T : Section E) (v : SU2Model) :
    ASDGeometry.Complement G → SU2Model :=
  fun q => nativeEndAdjointValue E side q (T q) v

theorem nativeEndAdjointValue_action (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (A : Fiber E q) (v : E.Fiber q) :
    nativeEndAdjointValue E side q A (ASDReference.endCoefficient E side q v) =
      ASDReference.endCoefficient E side q (AdjointFiber.toEnd _ A v) := by
  unfold nativeEndAdjointValue
  rw [← endTrivialization_apply E side q v,
    (endTrivialization E side).symm_apply_apply_mk
      (endOpen_mem_endTrivialization E side q hq)]


theorem nativeEndAdjointColumn_eq_germ (side : Bool)
    (T : Section E) (v : SU2Model) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (s : OriginalSection E)
    (hs : ∀ᶠ x in 𝓝 q, ASDReference.endCoefficient E side x (s x) = v) :
    nativeEndAdjointColumn E side T v =ᶠ[𝓝 q]
      (fun x => ASDReference.endCoefficient E side x (AdjointFiber.toEnd _ (T x) (s x))) := by
  filter_upwards [hs,(physicalEndOpen G side).isOpen.mem_nhds hq] with x hx hxend
  change nativeEndAdjointValue E side x (T x) v = _
  rw [← hx]
  exact nativeEndAdjointValue_action E side x hxend (T x) (s x)


variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
/-- Actual original native adjoint derivative in the original end frame.
The older source proof pattern is specialized to SAME S; current qualified
GG13 supplies the smooth tests. No unavailable old module is imported. -/
theorem originalEndAdjointConnection_column (hS : S.GeometryConditions)
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val)
    (X : TangentSpace (𝓡 4) q) (v : SU2Model) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let Bx := (S.boundary side).val (endBoundary S.completion side anchor q)
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) q X)
    nativeEndAdjointValue S.bundle side q (S.nativeAdjoint.val T q X) v =
      mvfderiv (𝓡 4) (nativeEndAdjointColumn S.bundle side T v) q X +
        WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          Bx i j * nativeEndAdjointValue S.bundle side q (T q) v j) -
        nativeEndAdjointValue S.bundle side q (T q)
          (WithLp.toLp 2 (fun i => ∑ j : Fin 2, Bx i j * v j)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  obtain ⟨s,hs,hsv⟩ := actual_globalEndFrameConstant S side q hq v
  have hv : ASDReference.endCoefficient S.bundle side q (s q) = v := hsv.self_of_nhds
  have hDs : mvfderiv (𝓡 4)
      (fun x => ASDReference.endCoefficient S.bundle side x (s x)) q X = 0 := by
    have he : (fun x => ASDReference.endCoefficient S.bundle side x (s x)) =ᶠ[𝓝 q]
        (fun _ => v) := hsv
    have hd : mvfderiv (𝓡 4)
        (fun x => ASDReference.endCoefficient S.bundle side x (s x)) q =
        mvfderiv (𝓡 4) (fun _ : ASDGeometry.Complement S.completion => v) q := by
      unfold mvfderiv
      rw [he.mfderiv_eq,he.eq_of_nhds]
      ext w
      rfl
    rw [hd,mvfderiv_const]
    rfl
  have hAs := originalEndReference_physical S.bundle S.boundary S.reference hS.ends side anchor s hs q hq ht X
  rw [hDs,zero_add,hv] at hAs
  have hTs := actualAdjoint_action_smooth S T hT s hs
  have hcol := nativeEndAdjointColumn_eq_germ S.bundle side T v q hq s hsv
  have hDTs : mvfderiv (𝓡 4) (nativeEndAdjointColumn S.bundle side T v) q X =
      mvfderiv (𝓡 4)
        (fun x => ASDReference.endCoefficient S.bundle side x (AdjointFiber.toEnd _ (T x) (s x))) q X := by
    unfold mvfderiv
    rw [hcol.mfderiv_eq,hcol.eq_of_nhds]
    rfl
  have hATs := originalEndReference_physical S.bundle S.boundary S.reference hS.ends side anchor
    (fun x => AdjointFiber.toEnd _ (T x) (s x)) hTs q hq ht X
  have hcolq : nativeEndAdjointValue S.bundle side q (T q) v =
      ASDReference.endCoefficient S.bundle side q (AdjointFiber.toEnd _ (T q) (s q)) :=
    hcol.self_of_nhds
  erw [← hDTs,← hcolq] at hATs
  have hD := S.nativeAdjoint.property.2 T s hT hs q X
  dsimp only [derivativeAction] at hD
  have hDc := congrArg (endCoefficientLinear S.bundle side q) hD
  rw [map_sub] at hDc
  simp only [endCoefficientLinear_apply S.bundle side q hq] at hDc
  have hleft : nativeEndAdjointValue S.bundle side q (S.nativeAdjoint.val T q X) v =
      ASDReference.endCoefficient S.bundle side q (AdjointFiber.toEnd _ (S.nativeAdjoint.val T q X) (s q)) := by
    rw [← hv]
    exact nativeEndAdjointValue_action S.bundle side q hq (S.nativeAdjoint.val T q X) (s q)
  have hright := nativeEndAdjointValue_action S.bundle side q hq (T q) (S.reference.val.val s q X)
  rw [hAs] at hright
  exact hleft.trans (hDc.trans (congrArg₂ (fun x y : SU2Model => x-y) hATs hright.symm))


end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndAdjoint
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndAdjoint.originalEndAdjointConnection_column
