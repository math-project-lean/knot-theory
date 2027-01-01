import P040NormalBoxProjectedCap

/-! Point restriction of the computed original projected AW cap, with no
assumed projection normalization. -/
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
theorem absoluteRestriction_is_quotient (Y : TopCat.{0}) (k : ℕ) (K : Set Y) :
    PD06.absoluteRestriction Y k K =
      HomologicalComplex.homologyMap (forgetChain (PD05.supportPair K)) k := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) k
  let F := TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff
  have h := pairChain_quotient_natural (PD05.supportRestrictPair (subset_univ K))
  change qPush (𝟙 Y) ≫ forgetChain (PD05.supportPair K) =
    forgetChain (PD05.supportPair (univ : Set Y)) ≫ PD05.supportRestrictChain (subset_univ K) at h
  rw [show qPush (𝟙 Y) = 𝟙 _ from F.map_id Y,Category.id_comp] at h
  unfold PD06.absoluteRestriction
  rw [PD06.absoluteToUnivSupport_is_projection]
  change H.map (forgetChain (PD05.supportPair (univ : Set Y))) ≫
    H.map (PD05.supportRestrictChain (subset_univ K)) = H.map (forgetChain (PD05.supportPair K))
  rw [←H.map_comp,←h]

#print axioms absoluteRestriction_is_quotient

variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 4)) (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)
variable (τ : (dualQ (normalTubePair Y T)).X 4)
variable (hτ : ((dualQ (normalTubePair Y T)).d 4 5).hom τ = 0)
variable (z : (relQ (tubeDiagonalPair T)).cycles 8)
variable (c : (awQChains (TopCat.of T)).X 8)
variable (read : (pairπ (tubeDiagonalPair T) 8).hom c =
  ((relQ (tubeDiagonalPair T)).iCycles 8).hom z)

def projectedRelativeCapClass : (awQChains Y).homology 4 :=
  (HomologicalComplex.homologyMap (qPush (tubeFirst T)) 4).hom
    (((awQChains (TopCat.of T)).homologyπ 4).hom
      (relativeCapCycle (TopCat.of T) (tubeOffDiagonal Y T) τ hτ z c read))

theorem projectedRelativeCap_point_readback
    (hT : IsOpen T) (p : Y) (hp : (p,p) ∈ T)
    (positive : (TopPair.singularHomologyMap (tubeAmbientPoint Y T p) coeff 8).hom
      (((relQ (tubeDiagonalPair T)).homologyπ 8).hom z) =
      PD05.primitivePointOrientation 8 literalEightClass (boxProductChart Y e)
        (boxProductChart_mem Y e ec) (p,p))
    (same : (TopPair.singularCohomologyMap
      (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 4).hom
        (cohomologyClass4 (normalTubePair Y T) τ hτ) =
          AD08.normalizedClass AD08.retainedCocycle) :
    (PD06.absoluteRestriction Y 4 {p}).hom
      (projectedRelativeCapClass Y τ hτ z c read) =
        PD05.primitivePointOrientation 4 literalFourClass e ec p := by
  rw [absoluteRestriction_is_quotient]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) 4
  have hf := congrArg H.map (tubePointFirst_forget Y T p)
  rw [H.map_comp,H.map_comp] at hf
  have he := ConcreteCategory.congr_hom hf
    (((awQChains (TopCat.of T)).homologyπ 4).hom
      (relativeCapCycle (TopCat.of T) (tubeOffDiagonal Y T) τ hτ z c read))
  change (TopPair.singularHomologyMap (tubePointFirst Y T p) coeff 4).hom
    ((HomologicalComplex.homologyMap
      (forgetChain (TopPair.ofSubset (X:=TopCat.of T) (tubeOffFirst Y T p))) 4).hom
      (((awQChains (TopCat.of T)).homologyπ 4).hom
        (relativeCapCycle (TopCat.of T) (tubeOffDiagonal Y T) τ hτ z c read))) =
    (HomologicalComplex.homologyMap (forgetChain (PD05.supportPair ({p} : Set Y))) 4).hom
      (projectedRelativeCapClass Y τ hτ z c read) at he
  apply he.symm.trans
  have hr := originalRelativeCap_public_readback (TopCat.of T) (tubeOffDiagonal Y T)
    (tubeOffFirst Y T p) τ hτ (tubeOffDiagonal_open Y T) (tubeOffFirst_open Y T p) z c read
  apply (congrArg (TopPair.singularHomologyMap (tubePointFirst Y T p) coeff 4).hom hr.symm).trans
  have hl := positiveProduct_local_box Y e ec G hT p hp
    (((relQ (tubeDiagonalPair T)).homologyπ 8).hom z) positive
  change (HomologicalComplex.homologyMap
    (SSetPair.chainComplexMap (relativeToFullPair (TopCat.of T)
      (tubeOffDiagonal Y T) (tubeOffFirst Y T p)) coeff) 8).hom
        (((relQ (tubeDiagonalPair T)).homologyπ 8).hom z) = normalBoxFullClass Y e G p at hl
  apply (congrArg (fun v : (relQ (tubePointFullPair Y T p)).homology 8 =>
    (TopPair.singularHomologyMap (tubePointFirst Y T p) coeff 4).hom
      ((publicHomologyCap (TopCat.of T) (tubeOffDiagonal Y T) (tubeOffFirst Y T p)
        SC20.actual PD01Data.actual PD02Data.actual 4 τ hτ
        (tubeOffDiagonal_open Y T) (tubeOffFirst_open Y T p) 4).hom v)) hl).trans
  exact normalBox_projected_cap44 Y e ec G τ hτ p same

#print axioms projectedRelativeCap_point_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
