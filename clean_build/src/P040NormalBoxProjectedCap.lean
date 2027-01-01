import P040NormalBoxFullClass

/-! The actual public cap of the positive local normal-first box projects
onto the original positive local four-class, by exact cap naturality. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
open DG01 DG01.RationalCap DG07 PD03Reentry1024 P040DG06 PD04 P040DG03

lemma pairChain_comp {P Q R : TopPair.{0}} (f : P ⟶ Q) (g : Q ⟶ R) :
    pairChainMap f ≫ pairChainMap g = pairChainMap (f ≫ g) := by
  let F := TopPair.toSSetPair ⋙ (SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff
  exact (F.map_comp f g).symm

#print axioms pairChain_comp

variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 4)) (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def normalBoxOutputPair (p : Y) : baseModelPair ⟶
    TopPair.ofSubset (X:=TopCat.of T) (tubeOffFirst Y T p) :=
  TopPair.ofSubsetMap (TopCat.ofHom (normalBoxMap Y e G p 1))
    (normalBox_base_off_point Y e G p)

def normalBoxBasePair (p : Y) : TopPair.ofSubset (X:=TopCat.of (V 4)) ({(0:V 4)}ᶜ : Set (V 4)) ⟶ PD05.supportPair ({p} : Set Y) :=
  TopPair.ofSubsetMap (TopCat.ofHom (normalBoxBaseMap Y e G p))
    (normalBoxBaseMap_off_zero Y e G p)

theorem normalBoxOutput_comp (p : Y) :
    normalBoxOutputPair Y e G p ≫ tubePointFirst Y T p =
      baseModelProjection ≫ normalBoxBasePair Y e G p := by
  apply TopPair.hom_ext_of_fst
  exact normalBox_first_commutes Y e G p

#print axioms normalBoxOutput_comp

theorem normalBoxOutput_homology (p : Y) :
    HomologicalComplex.homologyMap (pairChainMap (normalBoxOutputPair Y e G p)) 4 ≫
      HomologicalComplex.homologyMap (pairChainMap (tubePointFirst Y T p)) 4 =
    HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 4 ≫
      HomologicalComplex.homologyMap (pairChainMap (normalBoxBasePair Y e G p)) 4 := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) 4
  change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
  rw [←H.map_comp,←H.map_comp,pairChain_comp,pairChain_comp,normalBoxOutput_comp]

#print axioms normalBoxOutput_homology

variable (τ : (dualQ (normalTubePair Y T)).X 4)
variable (hτ : ((dualQ (normalTubePair Y T)).d 4 5).hom τ = 0)

include ec in
theorem normalBox_projected_cap44 (p : Y)
    (same : (TopPair.singularCohomologyMap
      (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 4).hom
        (cohomologyClass4 (normalTubePair Y T) τ hτ) =
          AD08.normalizedClass AD08.retainedCocycle) :
    (TopPair.singularHomologyMap (tubePointFirst Y T p) coeff 4).hom
      ((publicHomologyCap (TopCat.of T) (tubeOffDiagonal Y T) (tubeOffFirst Y T p)
        SC20.actual PD01Data.actual PD02Data.actual 4 τ
        hτ (tubeOffDiagonal_open Y T)
        (tubeOffFirst_open Y T p) 4).hom (normalBoxFullClass Y e G p)) =
      PD05.primitivePointOrientation 4 literalFourClass e ec p := by
  have hn := ConcreteCategory.congr_hom
    (publicHomologyCap_natural (TopCat.ofHom (normalBoxMap Y e G p 1))
      (normalBox_off_normal Y e G p 1) (normalBox_base_off_point Y e G p)
      SC20.actual PD01Data.actual PD02Data.actual 4 τ hτ
      (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl
      (tubeOffDiagonal_open Y T) (tubeOffFirst_open Y T p) 4) modelPublicCubeClass8
  change (publicHomologyCap (TopCat.of T) (tubeOffDiagonal Y T) (tubeOffFirst Y T p)
        SC20.actual PD01Data.actual PD02Data.actual 4 τ
        hτ (tubeOffDiagonal_open Y T)
        (tubeOffFirst_open Y T p) 4).hom (normalBoxFullClass Y e G p) =
    (HomologicalComplex.homologyMap (pairChainMap (normalBoxOutputPair Y e G p)) 4).hom
      ((publicHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
        SC20.actual PD01Data.actual PD02Data.actual 4
        ((pairChainMap (normalBoxPair Y e G p 1)).f 4 ≫ τ)
        (pullbackCochain4_closed _ τ hτ)
        (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4).hom
        modelPublicCubeClass8) at hn
  rw [hn]
  have hc := ConcreteCategory.congr_hom (normalBoxOutput_homology Y e G p)
    ((publicHomologyCap (TopCat.of (V 8)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 4
      ((pairChainMap (normalBoxPair Y e G p 1)).f 4 ≫ τ)
      (pullbackCochain4_closed _ τ hτ)
      (blockZero44_closed false).isOpen_compl (blockZero44_closed true).isOpen_compl 4).hom
      modelPublicCubeClass8)
  change _ = (HomologicalComplex.homologyMap (pairChainMap (normalBoxBasePair Y e G p)) 4).hom
    ((HomologicalComplex.homologyMap (pairChainMap baseModelProjection) 4).hom _) at hc
  apply hc.trans
  rw [normalBox_public_cap44 Y e G ec p τ hτ same]
  exact normalBoxBase_original_positive4 Y e ec G p

#print axioms normalBoxOutput_homology
#print axioms normalBox_projected_cap44
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
