import CT04OriginalSignedCubeCallsite
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualSamePointAbsoluteCalibration
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

section NativeChain
variable {Y : Type} [TopologicalSpace Y]

def actualClosedFourKernel (z : (chains Y).X 4) (hz : (chains Y).d 4 3 z = 0) :
    LinearMap.ker ((chains Y).sc 4).g.hom := ⟨z, by
  change (chains Y).d 4 ((ComplexShape.down ℕ).next 4) z = 0
  rw [ChainComplex.next_nat_succ 3]
  exact hz⟩

/-- The literal native absolute class of a closed integral four-chain. -/
def actualClosedFourClass (z : (chains Y).X 4) (hz : (chains Y).d 4 3 z = 0) :
    integralSingularHomology 4 Y :=
  moduleHomologyClass ((chains Y).sc 4) (actualClosedFourKernel z hz)

/-- A native punctured comparison is already a class identity on the same
projected chain. No rearrangement, alternative chart, or capping pair. -/
theorem literal_four_relative_readback (A : Set Y)
    (z m : (chains Y).X 4) (hz : (chains Y).d 4 3 z = 0)
    (hn : HomologousModulo 4 A z m) :
    ∃ u : LinearMap.ker ((integralRelativeChains A).sc 4).g.hom,
      u.val = ((integralRelativeChainSequence A).g.f 4).hom m ∧
      integralAbsoluteToRelative 4 A (actualClosedFourClass z hz) =
        moduleHomologyClass ((integralRelativeChains A).sc 4) u := by
  let B := integralRelativeChains A
  let S := B.sc 4
  let P : chains Y ⟶ B := (integralRelativeChainSequence A).g
  let SC := HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4
  let cyc := actualClosedFourKernel z hz
  let zQ : LinearMap.ker S.g.hom := moduleCycleMap (SC.map P) cyc
  obtain ⟨b,v,hv⟩ := hn
  change (push (singularSubspaceInclusion A)).f 4 v = z - m - (chains Y).d 5 4 b at hv
  have zero : (P.f 4).hom ((push (singularSubspaceInclusion A)).f 4 v) = 0 := by
    exact ConcreteCategory.congr_hom
      (congrArg (fun k => HomologicalComplex.Hom.f k 4) (integralRelativeChainSequence A).zero) v
  have dp : (P.f 4).hom ((chains Y).d 5 4 b) = (B.d 5 4).hom ((P.f 5).hom b) :=
    ConcreteCategory.congr_hom (P.comm 5 4).symm b
  have comp := congrArg (P.f 4).hom hv
  rw [zero,map_sub,map_sub,dp] at comp
  have dif : (P.f 4).hom z - (P.f 4).hom m = (B.d 5 4).hom ((P.f 5).hom b) := by
    exact sub_eq_zero.mp comp.symm
  have rep : (P.f 4).hom m = (P.f 4).hom z - (B.d 5 4).hom ((P.f 5).hom b) := by
    rw [← dif]
    abel
  have dz : (B.d 4 3).hom ((P.f 4).hom z) = 0 := by
    have h := zQ.property
    change B.d 4 ((ComplexShape.down ℕ).next 4) ((P.f 4).hom z) = 0 at h
    rw [ChainComplex.next_nat_succ 3] at h
    exact h
  have db : (B.d 4 3).hom ((B.d 5 4).hom ((P.f 5).hom b)) = 0 :=
    ConcreteCategory.congr_hom (B.d_comp_d 5 4 3) ((P.f 5).hom b)
  let u : LinearMap.ker S.g.hom := ⟨(P.f 4).hom m, by
    change B.d 4 ((ComplexShape.down ℕ).next 4) ((P.f 4).hom m) = 0
    rw [ChainComplex.next_nat_succ 3]
    change (B.d 4 3).hom ((P.f 4).hom m) = 0
    rw [rep,map_sub,dz,db,sub_self]⟩
  refine ⟨u,rfl,?_⟩
  have cls : integralAbsoluteToRelative 4 A (actualClosedFourClass z hz) = moduleHomologyClass S zQ :=
    moduleHomologyClass_map (SC.map P) cyc
  apply cls.trans
  apply (moduleHomologyClass_eq_iff S zQ u).mpr
  change ∃ w : B.X ((ComplexShape.down ℕ).prev 4), B.d ((ComplexShape.down ℕ).prev 4) 4 w = _
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
  exact ⟨(P.f 5).hom b,dif.symm⟩

/-- One-point uniqueness on the exact native absolute target needs precisely
injectivity of its actual point restriction, not a detector on a double. -/
theorem literal_rational_four_unique_of_point_injective (p : Y) (m : SupportH 4 {p})
    (hI : Injective (absoluteRestriction 4 {p}).hom)
    (z : AbsoluteH Y 4) (hz : (absoluteRestriction 4 {p}).hom z = m) :
    ∃! b : AbsoluteH Y 4, (absoluteRestriction 4 {p}).hom b = m :=
  ⟨z,hz,fun _ h => hI (h.trans hz.symm)⟩

end NativeChain

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "T" => capAttachmentTimeOpen x d

/-- Consume exactly the existing original signed cube and unchanged j_W(q).
The exact projected primitive is obtained as a relative cycle; its value
is not declared to be +1 until the independent physical local calibration. -/
theorem actual_CT04_same_signed_cube_absolute_point_class
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hD : AmbientFundamentalCycle d.disk D.ambientCycle) (t : T) (q : W)
    (hq : (𝓡∂ 4).IsInteriorPoint q) :
    let := actualAmbientTopology x d G
    let jW := actualCT09WInX x d G
    let A := ({jW q} : Set X)ᶜ
    ∃ a r g, q ∈ (globalPieceChart d.disk a).source ∧
      (0 : ℝ) < r ∧
      (∀ (π : Equiv.Perm (Fin 4)) (s : Convexity.StdSimplex ℝ (Fin 5)),
        ((globalPieceChart d.disk a).extend (𝓡∂ 4)) q + r • cubeSimplexValue 4 π s ∈
          ((globalPieceChart d.disk a).extend (𝓡∂ 4)).target) ∧
      (∀ (π : Equiv.Perm (Fin 4)) (s : Convexity.StdSimplex ℝ (Fin 5)),
        (g π) s = ((globalPieceChart d.disk a).extend (𝓡∂ 4)).symm
          (((globalPieceChart d.disk a).extend (𝓡∂ 4)) q + r • cubeSimplexValue 4 π s)) ∧
      ∃ (Z : (chains X).X 4) (hZ : (chains X).d 4 3 Z = 0)
        (u : LinearMap.ker ((integralRelativeChains A).sc 4).g.hom),
        u.val = ((integralRelativeChainSequence A).g.f 4).hom
          ((push jW).f 4 ((if 0 < globalOrientationCoefficient d.disk a
              (((globalPieceChart d.disk a).extend (𝓡∂ 4)) q) then 1 else -1) • cubeChain 4 g)) ∧
        integralAbsoluteToRelative 4 A (actualClosedFourClass Z hZ) =
          moduleHomologyClass ((integralRelativeChains A).sc 4) u ∧
        (absoluteRestriction 4 {jW q}).hom
          ((integerToRationalAbsoluteH X 4).hom (actualClosedFourClass Z hZ)) =
          (integerToRationalRelativeH A 4).hom
            (moduleHomologyClass ((integralRelativeChains A).sc 4) u) := by
  let := actualAmbientTopology x d G
  intro _ jW A
  obtain ⟨a,r,g,ha,hr,ht,hg,Z,hZ,hl⟩ :=
    actual_CT04_frozen_positive_cube_on_actual_X_puncture x d G D hD t q hq
  obtain ⟨u,hu,hh⟩ := literal_four_relative_readback A Z _ hZ hl
  exact ⟨a,r,g,ha,hr,ht,hg,Z,hZ,u,hu,hh,
    (integerToRationalAbsoluteH_restrict 4 {jW q} (actualClosedFourClass Z hZ)).trans
      (congrArg (integerToRationalRelativeH A 4).hom hh)⟩

#print axioms literal_four_relative_readback
#print axioms literal_rational_four_unique_of_point_injective
#print axioms actual_CT04_same_signed_cube_absolute_point_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualSamePointAbsoluteCalibration
