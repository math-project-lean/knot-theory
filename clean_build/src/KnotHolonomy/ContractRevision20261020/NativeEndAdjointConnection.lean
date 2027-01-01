import KnotHolonomy.ContractRevision20261020.NativeEndReferenceCalculus
import KnotHolonomy.ContractRevision20261020.NativeOriginalSectionCalculus
import KnotHolonomy.ContractRevision20261020.NativeAdjointLocalProductRule

/-! The actual induced adjoint derivative in the retained end frame.
The original rank-two EndReferenceCondition supplies the boundary
commutator and the zero temporal coefficient. Genuine global smooth
tests are constructed with the required constant end-frame germ. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeEndAdjointConnection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open NativeEndFrameRegularity NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeCovariantCalculus NativeCurvatureUniqueness PositiveWeightSupply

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

/-- One actual global test section with the specified constant end-frame
germ. Smoothness comes from the retained atlas and a genuine bump. -/
theorem exists_globalEndFrameConstant (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (v : SU2Model) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∃ s : OriginalSection E, SmoothOriginalSection E s ∧
      ∀ᶠ x in 𝓝 q, ASDReference.endCoefficient E side x (s x) = v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := originalSmoothBundle E
  letI := endTrivialization_memAtlas E side
  let e := endTrivialization E side
  have hlocal : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun x => (⟨x,e.symm x v⟩ : TotalSpace SU2Model E.Fiber)) e.baseSet := by
    intro x hx
    rw [e.contMDiffWithinAt_section _ hx]
    have hc : ContMDiffWithinAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞
        (fun _ : ASDGeometry.Complement G => v) e.baseSet x := contMDiffWithinAt_const
    apply hc.congr
    · intro y hy
      exact congrArg (fun t : ASDGeometry.Complement G × SU2Model => t.2)
        (e.apply_mk_symm hy v)
    · exact congrArg (fun t : ASDGeometry.Complement G × SU2Model => t.2)
        (e.apply_mk_symm hx v)
  obtain ⟨psi,_,hpsi⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
      (e.open_baseSet.mem_nhds (endOpen_mem_endTrivialization E side q hq))
  let s : OriginalSection E :=
    (psi : ASDGeometry.Complement G → ℝ) • (fun x => e.symm x v)
  have hs : SmoothOriginalSection E s :=
    ContMDiffOn.smul_section_of_tsupport psi.contMDiff.contMDiffOn e.open_baseSet hpsi hlocal
  have heq : ∀ᶠ x in 𝓝 q, s x = e.symm x v := by
    filter_upwards [psi.eventuallyEq_one] with x hx
    simp only [s,Pi.smul_apply',hx,Pi.one_apply,one_smul]
  refine ⟨s,hs,?_⟩
  filter_upwards [heq,e.open_baseSet.mem_nhds
    (endOpen_mem_endTrivialization E side q hq)] with x hx hxbase
  rw [hx,← endTrivialization_apply E side x (e.symm x v)]
  exact congrArg (fun t : ASDGeometry.Complement G × SU2Model => t.2)
    (e.apply_mk_symm hxbase v)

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

variable (J : ASDAdjoint.Geometry E)

theorem nativeEndAdjointColumn_contMDiffAt (side : Bool)
    (T : Section E) (hT : SmoothSection E J T) (v : SU2Model)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞ (nativeEndAdjointColumn E side T v) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  obtain ⟨s,hs,hsv⟩ := exists_globalEndFrameConstant E side q hq v
  have hTs := originalAdjointEnd_section_smooth E J T hT s hs
  exact (endCoefficient_contMDiffAt E side
    (fun x => AdjointFiber.toEnd _ (T x) (s x)) hTs q hq).congr_of_eventuallyEq
      (nativeEndAdjointColumn_eq_germ E side T v q hq s hsv)

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
/-- The exact induced reference derivative is the derivative of the same
end coefficient plus the original boundary matrix commutator. The only
connection hypothesis is the original EndReferenceCondition. -/
theorem nativeEndAdjointConnection_column
    (side : Bool) (anchor : physicalEndOpen G side)
    (T : Section E) (hT : SmoothSection E J T)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (ht : 1 < actualAttachedTime d q.val)
    (X : TangentSpace (𝓡 4) q) (v : SU2Model) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let Bx := (B side).val (endBoundary G side anchor q)
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) q X)
    nativeEndAdjointValue E side q (Dref.val T q X) v =
      mvfderiv (𝓡 4) (nativeEndAdjointColumn E side T v) q X +
        WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          Bx i j * nativeEndAdjointValue E side q (T q) v j) -
        nativeEndAdjointValue E side q (T q)
          (WithLp.toLp 2 (fun i => ∑ j : Fin 2, Bx i j * v j)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  obtain ⟨s,hs,hsv⟩ := exists_globalEndFrameConstant E side q hq v
  have hv : ASDReference.endCoefficient E side q (s q) = v := hsv.self_of_nhds
  have hDs : mvfderiv (𝓡 4)
      (fun x => ASDReference.endCoefficient E side x (s x)) q X = 0 := by
    have he : (fun x => ASDReference.endCoefficient E side x (s x)) =ᶠ[𝓝 q]
        (fun _ => v) := hsv
    have hd : mvfderiv (𝓡 4)
        (fun x => ASDReference.endCoefficient E side x (s x)) q =
        mvfderiv (𝓡 4) (fun _ : ASDGeometry.Complement G => v) q := by
      unfold mvfderiv
      rw [he.mfderiv_eq,he.eq_of_nhds]
      ext w
      rfl
    rw [hd,mvfderiv_const]
    rfl
  have hAs := originalEndReference_physical E B Aref hA side anchor s hs q hq ht X
  rw [hDs,zero_add,hv] at hAs
  have hTs := originalAdjointEnd_section_smooth E J T hT s hs
  have hcol := nativeEndAdjointColumn_eq_germ E side T v q hq s hsv
  have hDTs : mvfderiv (𝓡 4) (nativeEndAdjointColumn E side T v) q X =
      mvfderiv (𝓡 4)
        (fun x => ASDReference.endCoefficient E side x (AdjointFiber.toEnd _ (T x) (s x))) q X := by
    unfold mvfderiv
    rw [hcol.mfderiv_eq,hcol.eq_of_nhds]
    rfl
  have hATs := originalEndReference_physical E B Aref hA side anchor
    (fun x => AdjointFiber.toEnd _ (T x) (s x)) hTs q hq ht X
  have hcolq : nativeEndAdjointValue E side q (T q) v =
      ASDReference.endCoefficient E side q (AdjointFiber.toEnd _ (T q) (s q)) :=
    hcol.self_of_nhds
  erw [← hDTs,← hcolq] at hATs
  have hD := Dref.property.2 T s hT hs q X
  dsimp only [derivativeAction] at hD
  have hDc := congrArg (endCoefficientLinear E side q) hD
  rw [map_sub] at hDc
  simp only [endCoefficientLinear_apply E side q hq] at hDc
  have hleft : nativeEndAdjointValue E side q (Dref.val T q X) v =
      ASDReference.endCoefficient E side q (AdjointFiber.toEnd _ (Dref.val T q X) (s q)) := by
    rw [← hv]
    exact nativeEndAdjointValue_action E side q hq (Dref.val T q X) (s q)
  have hright := nativeEndAdjointValue_action E side q hq (T q) (Aref.val.val s q X)
  rw [hAs] at hright
  exact hleft.trans (hDc.trans (congrArg₂ (fun x y : SU2Model => x-y) hATs hright.symm))

#print axioms exists_globalEndFrameConstant
#print axioms nativeEndAdjointColumn_contMDiffAt
#print axioms nativeEndAdjointConnection_column

end KnotHolonomy.ContractRevision20261020.NativeEndAdjointConnection
