import SC25OriginalThreeCube
import P013StaircaseReadback
import P013OriginalPrismComparison

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

/-- The original GC01 tangent-normal split supplies the suspension coordinate. -/
def threeSuspensionPoint (r : ℝ) (y : PD04.V 3) : PD04.V 4 :=
  GC01.tangentNormalSplit4.symm (y.ofLp,r)

def threeSuspensionEndpoint (r : ℝ) : C(PD04.V 3,PD04.V 4) where
  toFun := threeSuspensionPoint r
  continuous_toFun := by unfold threeSuspensionPoint; fun_prop

def threeSuspensionH : TopCat.Homotopy
    (TopCat.ofHom (threeSuspensionEndpoint (-1)))
    (TopCat.ofHom (threeSuspensionEndpoint 1)) where
  toFun := fun z => threeSuspensionPoint (2 * z.1.val - 1) z.2
  continuous_toFun := by unfold threeSuspensionPoint; fun_prop
  map_zero_left := by intro y; change threeSuspensionPoint (2 * (0:ℝ) - 1) y = _; norm_num; rfl
  map_one_left := by intro y; change threeSuspensionPoint (2 * (1:ℝ) - 1) y = _; norm_num; rfl

theorem threeSuspensionPoint_avoids (r : ℝ) {y : PD04.V 3} (hy : y ≠ 0) :
    threeSuspensionPoint r y ≠ 0 := by
  intro he
  have hh := congrArg GC01.tangentNormalSplit4 he
  simp only [threeSuspensionPoint,ContinuousLinearEquiv.apply_symm_apply,map_zero] at hh
  have hv := congrArg Prod.fst hh
  apply hy
  exact WithLp.ofLp_injective 2 hv

theorem threeSuspensionEndpoint_avoids (r : ℝ) :
    MapsTo (⇑(threeSuspensionEndpoint r)) ({0}ᶜ : Set (PD04.V 3)) ({0}ᶜ : Set (PD04.V 4)) := by
  intro y hy
  exact threeSuspensionPoint_avoids r hy

def threeSuspensionPairEndpoint (r : ℝ) :
    TopPair.ofSubset (X := TopCat.of (PD04.V 3)) ({0}ᶜ : Set (PD04.V 3)) ⟶
      TopPair.ofSubset (X := TopCat.of (PD04.V 4)) ({0}ᶜ : Set (PD04.V 4)) :=
  DG01.RationalCap.subsetMap (threeSuspensionEndpoint r) (threeSuspensionEndpoint_avoids r)

def threeSuspensionPairH : TopPair.Homotopy
    (threeSuspensionPairEndpoint (-1)) (threeSuspensionPairEndpoint 1) where
  fst := threeSuspensionH
  snd :=
    { toFun := fun z => ⟨threeSuspensionH (z.1,z.2.val),
        threeSuspensionPoint_avoids _ z.2.property⟩
      continuous_toFun := (threeSuspensionH.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := by intro y; apply Subtype.ext; exact threeSuspensionH.map_zero_left y.val
      map_one_left := by intro y; apply Subtype.ext; exact threeSuspensionH.map_one_left y.val }
  w := by rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
