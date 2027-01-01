import P040SigmaNormalBoxProjectedCap
import P040SigmaPublicCapReadback
import P040ProjectedCapPointReadback

/-! Point restriction of the computed original projected AW cap, with no
assumed projection normalization. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaGlue
open DG01 DG01.RationalCap DG07 PD03Reentry1024 P040SigmaModel PD04 P040DG06Glue
variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 2)) (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)
variable (τ : (dualQ (normalTubePair Y T)).X 2)
variable (hτ : ((dualQ (normalTubePair Y T)).d 2 3).hom τ = 0)
variable (z : (relQ (tubeDiagonalPair T)).cycles 4)
variable (c : (awQChains (TopCat.of T)).X 4)
variable (read : (pairπ (tubeDiagonalPair T) 4).hom c =
  ((relQ (tubeDiagonalPair T)).iCycles 4).hom z)

def projectedRelativeCapClass : (awQChains Y).homology 2 :=
  (HomologicalComplex.homologyMap (qPush (tubeFirst T)) 2).hom
    (((awQChains (TopCat.of T)).homologyπ 2).hom
      (relativeCapCycle (TopCat.of T) (tubeOffDiagonal Y T) τ hτ z c read))

theorem projectedRelativeCap_point_readback
    (hT : IsOpen T) (p : Y) (hp : (p,p) ∈ T)
    (positive : (TopPair.singularHomologyMap (tubeAmbientPoint Y T p) coeff 4).hom
      (((relQ (tubeDiagonalPair T)).homologyπ 4).hom z) =
      PD05.primitivePointOrientation 4 literalFourClass (boxProductChart Y e)
        (boxProductChart_mem Y e ec) (p,p))
    (same : (TopPair.singularCohomologyMap
      (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 2).hom
        (cohomologyClass2 (normalTubePair Y T) τ hτ) =
          planeNormalizedClass) :
    (PD06.absoluteRestriction Y 2 {p}).hom
      (projectedRelativeCapClass Y τ hτ z c read) =
        PD05.primitivePointOrientation 2 literalPlaneTwo e ec p := by
  rw [absoluteRestriction_is_quotient]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) 2
  have hf := congrArg H.map (tubePointFirst_forget Y T p)
  rw [H.map_comp,H.map_comp] at hf
  have he := ConcreteCategory.congr_hom hf
    (((awQChains (TopCat.of T)).homologyπ 2).hom
      (relativeCapCycle (TopCat.of T) (tubeOffDiagonal Y T) τ hτ z c read))
  change (TopPair.singularHomologyMap (tubePointFirst Y T p) coeff 2).hom
    ((HomologicalComplex.homologyMap
      (forgetChain (TopPair.ofSubset (X:=TopCat.of T) (tubeOffFirst Y T p))) 2).hom
      (((awQChains (TopCat.of T)).homologyπ 2).hom
        (relativeCapCycle (TopCat.of T) (tubeOffDiagonal Y T) τ hτ z c read))) =
    (HomologicalComplex.homologyMap (forgetChain (PD05.supportPair ({p} : Set Y))) 2).hom
      (projectedRelativeCapClass Y τ hτ z c read) at he
  apply he.symm.trans
  have hr := originalRelativeCap_public_readback (TopCat.of T) (tubeOffDiagonal Y T)
    (tubeOffFirst Y T p) τ hτ (tubeOffDiagonal_open Y T) (tubeOffFirst_open Y T p) z c read
  apply (congrArg (TopPair.singularHomologyMap (tubePointFirst Y T p) coeff 2).hom hr.symm).trans
  have hl := positiveProduct_local_box Y e ec G hT p hp
    (((relQ (tubeDiagonalPair T)).homologyπ 4).hom z) positive
  change (HomologicalComplex.homologyMap
    (SSetPair.chainComplexMap (relativeToFullPair (TopCat.of T)
      (tubeOffDiagonal Y T) (tubeOffFirst Y T p)) coeff) 4).hom
        (((relQ (tubeDiagonalPair T)).homologyπ 4).hom z) = normalBoxFullClass Y e G p at hl
  apply (congrArg (fun v : (relQ (tubePointFullPair Y T p)).homology 4 =>
    (TopPair.singularHomologyMap (tubePointFirst Y T p) coeff 2).hom
      ((publicHomologyCap (TopCat.of T) (tubeOffDiagonal Y T) (tubeOffFirst Y T p)
        SC20.actual PD01Data.actual PD02Data.actual 2 τ hτ
        (tubeOffDiagonal_open Y T) (tubeOffFirst_open Y T p) 2).hom v)) hl).trans
  exact normalBox_projected_cap22 Y e ec G τ hτ p same

#print axioms projectedRelativeCap_point_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaGlue
