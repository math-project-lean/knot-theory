import SC25IntegralPairIso
import SC25NullPrism

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

theorem threeSuspensionEndpoint_nonzero (r : ℝ) (hr : r ≠ 0) (y : PD04.V 3) :
    threeSuspensionEndpoint r y ≠ 0 := by
  intro he
  have hh := congrArg (fun v => (GC01.tangentNormalSplit4 v).2) he
  exact hr (by simpa [threeSuspensionEndpoint,threeSuspensionPoint] using hh)

def threeSuspensionEndpointPunct (r : ℝ) (hr : r ≠ 0) :
    C(PD04.V 3,({0}ᶜ : Set (PD04.V 4))) where
  toFun := fun y => ⟨threeSuspensionEndpoint r y,threeSuspensionEndpoint_nonzero r hr y⟩
  continuous_toFun := (threeSuspensionEndpoint r).continuous.subtype_mk _

theorem threeSuspensionEndpoint_chain_zero (r : ℝ) (hr : r ≠ 0) :
    TopPair.singularChainComplexMap (threeSuspensionPairEndpoint r)
      integralSingularCoefficients = 0 := by
  change SSetPair.chainComplexMap
    (TopPair.toSSetPair.map (threeSuspensionPairEndpoint r)) integralSingularCoefficients = 0
  apply P013Admissible.relativeMap_eq_zero_of_factor integralSingularCoefficients
    (TopPair.toSSetPair.map (threeSuspensionPairEndpoint r))
    (TopCat.toSSet.map (TopCat.ofHom (threeSuspensionEndpointPunct r hr)))
  rfl

/-- The original topological pair prism, whose two endpoint maps are zero. -/
def threeSuspensionPairNullH : Homotopy
    (0 : (integralTopPair ({0}ᶜ : Set (PD04.V 3))).singularChainComplex integralSingularCoefficients ⟶
      (integralTopPair ({0}ᶜ : Set (PD04.V 4))).singularChainComplex integralSingularCoefficients) 0 where
  hom := (threeSuspensionPairH.singularChainComplexMap integralSingularCoefficients).hom
  zero := (threeSuspensionPairH.singularChainComplexMap integralSingularCoefficients).zero
  comm k := by
    have h := (threeSuspensionPairH.singularChainComplexMap integralSingularCoefficients).comm k
    have h0 := congrArg (fun f => f.f k)
      (threeSuspensionEndpoint_chain_zero (-1) (by norm_num))
    have h1 := congrArg (fun f => f.f k)
      (threeSuspensionEndpoint_chain_zero 1 (by norm_num))
    rw [h0,h1] at h
    exact h

/-- Transport through the canonical two-cokernel comparison preserves
both the literal absolute projection and the actual staircase operators. -/
def threeSuspensionTransported :=
  (threeSuspensionPairNullH.compLeft
    (integralPairIso ({0}ᶜ : Set (PD04.V 3))).hom).compRight
      (integralPairIso ({0}ᶜ : Set (PD04.V 4))).inv

/-- The genuine suspension prism on the original integral relative
chains, with both endpoint maps equal to zero. -/
def threeSuspensionRelativeH : Homotopy
    (0 : integralRelativeChains ({0}ᶜ : Set (PD04.V 3)) ⟶
      integralRelativeChains ({0}ᶜ : Set (PD04.V 4))) 0 where
  hom := threeSuspensionTransported.hom
  zero := threeSuspensionTransported.zero
  comm k := by
    simpa only [comp_zero,zero_comp] using threeSuspensionTransported.comm k

theorem threeSuspensionRelativeH_readback (p q : ℕ) :
    (integralRelativeChainSequence ({0}ᶜ : Set (PD04.V 3))).g.f p ≫
      threeSuspensionRelativeH.hom p q =
    (threeSuspensionH.singularChainComplexFunctorObjMap integralSingularCoefficients).hom p q ≫
      (integralRelativeChainSequence ({0}ᶜ : Set (PD04.V 4))).g.f q := by
  change (integralRelativeChainSequence ({0}ᶜ : Set (PD04.V 3))).g.f p ≫
    ((integralPairIso ({0}ᶜ : Set (PD04.V 3))).hom.f p ≫
      (threeSuspensionPairH.singularChainComplexMap integralSingularCoefficients).hom p q ≫
        (integralPairIso ({0}ᶜ : Set (PD04.V 4))).inv.f q) = _
  rw [← Category.assoc,integralPairIso_hom_π,← Category.assoc,
    threeSuspensionPairH.singularChainComplexMap_hom,Category.assoc,
    integralPairIso_inv_π]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
