import CT04ActualOriginalInnerBoundaryH3
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalRelativeH4Bound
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

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph
open _root_.Topology





open KnotHolonomy.Unknotting.KnotType TauCeti
open NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4
open CT04ActualOriginalInnerBoundaryH3

private abbrev Z4 := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev HC (n : ℕ) (Y : Type) [TopologicalSpace Y] := integralSingularHomology n Y
private abbrev HF (n : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z4

variable {K : Representative} (d : ImmersedDisk K)
local notation "W" => GlobalBlowup d
local notation "J" => OriginalBoundary d
local notation "Out" => Set.range (originalOuterBoundaryMap d)
local notation "Inn" => Set.range (originalInnerBoundaryMap d)

/-- Exact integral top-relative rank bound on the actual original W.
Native boundary LES puts H4(W,∂W) into the H3 of its two actual sphere
components. There is no kernel contribution from the actual inner
sphere, so the outer coordinate alone detects the relative group. -/
theorem actual_CT04_original_W_relative_H4_embeds_in_Z :
    ∃ g : integralRelativeHomology 4 J →ₗ[ℤ] ℤ, Injective g := by
  let a : C(↥Out,↥J) := singularSubspaceInclusion Out
  let b : C(↥Inn,↥J) := singularSubspaceInclusion Inn
  let i : C(↥J,W) := singularSubspaceInclusion J
  let p := TopCat.toSSet.map (TopCat.ofHom a)
  let q := TopCat.toSSet.map (TopCat.ofHom b)
  let f : HC 3 ↥Out ⊞ HC 3 ↥Inn ⟶ HC 3 ↥J :=
    SSet.mayerVietorisFromBiprod Z4 p q 3
  have hO : IsOpen Out := originalOuterBoundaryRange_isOpen d
  have hI : IsOpen Inn := originalInnerBoundaryRange_isOpen d
  have hC : Out ∪ Inn = univ := originalBoundaryRanges_cover d
  have hD : Disjoint Out Inn := originalBoundaryRanges_disjoint d
  let : IsEmpty ↥(Out ∩ Inn) := ⟨fun z => Set.disjoint_left.mp hD z.property.1 z.property.2⟩
  have zI (n : ℕ) (hn : 0<n) : IsZero (HC n ↥(Out ∩ Inn)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat ℤ) n Z4 (TopCat.of ↥(Out ∩ Inn)) hn.ne'
  let ex2 := TopCat.mayerVietoris_exact₂ (X:=TopCat.of ↥J) Z4 hO hI hC 3
  let ex3 := TopCat.mayerVietoris_exact₃ (X:=TopCat.of ↥J) Z4 hO hI hC 3 2 rfl
  let : Mono f := ex2.mono_g ((zI 3 (by decide)).eq_of_src _ _)
  let : Epi f := ex3.epi_f ((zI 2 (by decide)).eq_of_tgt _ _)
  let : IsIso f := isIso_of_mono_of_epi f
  let E := asIso f
  have right : (biprod.inr : HC 3 ↥Inn ⟶ HC 3 ↥Out ⊞ HC 3 ↥Inn) ≫ f =
      ModuleCat.ofHom (integralSingularHomologyMap 3 b) :=
    SSet.inr_mayerVietorisFromBiprod Z4 p q 3
  let EO : HC 3 UnitS3 ≅ HC 3 ↥Out :=
    (HF 3).mapIso (TopCat.isoOfHomeo (originalOuterBoundaryHomeomorph d))
  let ES : HC 3 UnitS3 ≅ HC 3 ↥Inn :=
    (HF 3).mapIso (TopCat.isoOfHomeo (originalInnerBoundaryHomeomorph d))
  let lin : HC 3 ↥Out ≃ₗ[ℤ] ℤ :=
    EO.toLinearEquiv.symm.trans (integralSphereTopHomologyEquiv 2 E4 (by simp))
  let gI := integralSingularHomologyMap 3 (i.comp b)
  have ej : (i.comp b).comp (↑(originalInnerBoundaryHomeomorph d):C(UnitS3,↥Inn)) =
      actualInnerBoundaryToW d := by
    apply ContinuousMap.ext
    intro θ
    rfl
  have eIH : gI.comp ES.hom.hom =
      integralSingularHomologyMap 3 (actualInnerBoundaryToW d) := by
    change gI.comp (integralSingularHomologyMap 3
      (↑(originalInnerBoundaryHomeomorph d):C(UnitS3,↥Inn))) = _
    rw [← integralSingularHomologyMap_comp,ej]
  have hIinj : Injective gI := by
    intro y z hyz
    obtain ⟨u,hu⟩ := ES.toLinearEquiv.surjective y
    obtain ⟨v,hv⟩ := ES.toLinearEquiv.surjective z
    have en : integralSingularHomologyMap 3 (actualInnerBoundaryToW d) u =
        integralSingularHomologyMap 3 (actualInnerBoundaryToW d) v := by
      rw [← eIH]
      change gI (ES.toLinearEquiv u) = gI (ES.toLinearEquiv v)
      rw [hu,hv]
      exact hyz
    exact hu.symm.trans ((congrArg ES.toLinearEquiv
      (actual_CT04_inner_boundary_H3_injective d en)).trans hv)
  let δ := integralRelativeConnecting 3 J
  let fOut := (biprod.fst : HC 3 ↥Out ⊞ HC 3 ↥Inn ⟶ HC 3 ↥Out)
  let fIn := (biprod.snd : HC 3 ↥Out ⊞ HC 3 ↥Inn ⟶ HC 3 ↥Inn)
  let L : integralRelativeHomology 4 J →ₗ[ℤ] ℤ :=
    lin.toLinearMap.comp (fOut.hom.comp (E.inv.hom.comp δ))
  refine ⟨L,(LinearMap.ker_eq_bot).mp (le_antisymm ?_ bot_le)⟩
  intro z hz
  let y := E.inv (δ z)
  have ho : fOut y = 0 := by
    apply lin.injective
    change L z = lin 0
    rw [map_zero]
    exact hz
  have tot : (biprod.inr : HC 3 ↥Inn ⟶ HC 3 ↥Out ⊞ HC 3 ↥Inn) (fIn y) = y := by
    have t : CategoryTheory.CategoryStruct.comp fOut
        (biprod.inl : HC 3 ↥Out ⟶ HC 3 ↥Out ⊞ HC 3 ↥Inn) +
        CategoryTheory.CategoryStruct.comp fIn
          (biprod.inr : HC 3 ↥Inn ⟶ HC 3 ↥Out ⊞ HC 3 ↥Inn) =
        𝟙 (HC 3 ↥Out ⊞ HC 3 ↥Inn) := biprod.total
    have h := ConcreteCategory.congr_hom t y
    change ((biprod.inl : HC 3 ↥Out ⟶ HC 3 ↥Out ⊞ HC 3 ↥Inn) (fOut y)) +
      (biprod.inr : HC 3 ↥Inn ⟶ HC 3 ↥Out ⊞ HC 3 ↥Inn) (fIn y) = y at h
    rw [ho,map_zero,zero_add] at h
    exact h
  have hp : f y = δ z :=
    ConcreteCategory.congr_hom E.inv_hom_id (δ z)
  have hright : integralSingularHomologyMap 3 b (fIn y) = δ z := by
    have eq := ConcreteCategory.congr_hom right (fIn y)
    change f ((biprod.inr : HC 3 ↥Inn ⟶ HC 3 ↥Out ⊞ HC 3 ↥Inn) (fIn y)) =
      integralSingularHomologyMap 3 b (fIn y) at eq
    rw [tot,hp] at eq
    exact eq.symm
  have hzero : integralSingularHomologyMap 3 i (δ z) = 0 :=
    (integralRelative_exact_subspace 3 J (δ z)).2 ⟨z,rfl⟩
  have gz : gI (fIn y) = 0 := by
    change integralSingularHomologyMap 3 (i.comp b) (fIn y) = 0
    rw [integralSingularHomologyMap_comp]
    change integralSingularHomologyMap 3 i (integralSingularHomologyMap 3 b (fIn y)) = 0
    rwa [hright]
  have y0 : fIn y = 0 := hIinj (gz.trans (map_zero gI).symm)
  rw [y0,map_zero] at hright
  apply (Submodule.mem_bot ℤ).2
  exact actualGlobalBoundaryConnectingH4_injective d (hright.symm.trans (map_zero δ).symm)

#print axioms actual_CT04_original_W_relative_H4_embeds_in_Z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalRelativeH4Bound
