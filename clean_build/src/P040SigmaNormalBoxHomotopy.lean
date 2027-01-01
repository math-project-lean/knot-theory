import P040SigmaNormalBoxGeometry
import P040SigmaThomGauge

/-! The actual base contraction in a positive normal-first box is a
homotopy of the original diagonal-complement pairs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
open Set CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open KnotHolonomy.ContractRevision20261109
open DG01 DG01.RationalCap DG07 PD04

variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (V 2))
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def normalBoxContinuous (p : Y) : C(unitInterval × V 4,T) where
  toFun z := ⟨((e p).symm (boxBaseCoordinate Y e p (G.radius p) z.1 (blockProj true z.2)),
      (e p).symm (boxSecondCoordinate Y e p (G.radius p) z.1 (blockProj false z.2) (blockProj true z.2))),
      G.tube_inside p z.1 (blockProj false z.2) (blockProj true z.2)⟩
  continuous_toFun := by
    have hb : Continuous (fun z : unitInterval × V 4 =>
        boxBaseCoordinate Y e p (G.radius p) z.1 (blockProj true z.2)) := by
      unfold boxBaseCoordinate
      exact continuous_const.add
        (((continuous_subtype_val.comp continuous_fst).mul_const (G.radius p)).smul
          (clamped2.continuous.comp ((blockProj true).continuous.comp continuous_snd)))
    have hn : Continuous (fun z : unitInterval × V 4 =>
        boxSecondCoordinate Y e p (G.radius p) z.1 (blockProj false z.2) (blockProj true z.2)) := by
      unfold boxSecondCoordinate
      exact hb.add ((clamped2.continuous.comp
        ((blockProj false).continuous.comp continuous_snd)).const_smul (G.radius p))
    exact (((e p).symm.continuousOn.comp_continuous hb (fun z => G.base_inside p z.1 _)).prodMk
      ((e p).symm.continuousOn.comp_continuous hn (fun z => G.second_inside p z.1 _ _))).subtype_mk _

def normalBoxMap (p : Y) (s : unitInterval) : C(V 4,T) :=
  (normalBoxContinuous Y e G p).comp ((ContinuousMap.const (V 4) s).prodMk (ContinuousMap.id (V 4)))

theorem normalBox_off_normal (p : Y) (s : unitInterval) :
    MapsTo (normalBoxMap Y e G p s) (fun v => blockProj false v ≠ 0)
      (fun q : T => q.val.1 ≠ q.val.2) := by
  intro v hv he
  have h := congrArg (e p) he
  change e p ((e p).symm (boxBaseCoordinate Y e p (G.radius p) s (blockProj true v))) =
    e p ((e p).symm (boxSecondCoordinate Y e p (G.radius p) s (blockProj false v) (blockProj true v))) at h
  rw [(e p).right_inv (G.base_inside p s _),
    (e p).right_inv (G.second_inside p s _ _)] at h
  have hz : G.radius p • clamped2 (blockProj false v) = 0 := by
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hz' : clamped2 (blockProj false v) = 0 :=
    (smul_eq_zero.mp hz).resolve_left (ne_of_gt (G.radius_pos p))
  exact hv ((clamped2_eq_zero_iff _).mp hz')

def normalBoxPair (p : Y) (s : unitInterval) : normalFirstModelPair ⟶ normalTubePair Y T :=
  subsetMap (normalBoxMap Y e G p s) (normalBox_off_normal Y e G p s)

def normalBoxH (p : Y) : TopCat.Homotopy
    (TopCat.ofHom (normalBoxMap Y e G p 0)) (TopCat.ofHom (normalBoxMap Y e G p 1)) where
  toFun := normalBoxContinuous Y e G p
  continuous_toFun := (normalBoxContinuous Y e G p).continuous
  map_zero_left := fun _ => rfl
  map_one_left := fun _ => rfl

def normalBoxPairH (p : Y) : TopPair.Homotopy
    (normalBoxPair Y e G p 0) (normalBoxPair Y e G p 1) where
  fst := normalBoxH Y e G p
  snd :=
    { toFun := fun z => ⟨normalBoxH Y e G p (z.1,z.2.val),normalBox_off_normal Y e G p z.1 z.2.property⟩
      continuous_toFun := ((normalBoxH Y e G p).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  w := by rfl

theorem normalBoxPair_zero
    (ec : ∀ p, p ∈ (e p).source) (p : Y) :
    normalBoxPair Y e G p 0 = normalFirstModelProjection ≫
      normalFiberPair Y e (G.normalFiberGeometry Y e ec) p := by
  apply TopPair.hom_ext_of_fst
  · ext v
    apply Subtype.ext
    apply Prod.ext
    · change (e p).symm (e p p + (((0:unitInterval):ℝ)*G.radius p) • clamped2 (blockProj true v)) = p
      simpa using (e p).left_inv (ec p)
    · change (e p).symm (boxSecondCoordinate Y e p (G.radius p) 0 (blockProj false v) (blockProj true v)) =
        (e p).symm (normalCoordinate Y e p (G.radius p) (blockProj false v))
      simp [boxSecondCoordinate,boxBaseCoordinate,normalCoordinate]

/-- Contracting the actual base coordinate reads the same Thom class as
its normal fibre in precisely the original rank-two punctured model. -/
theorem normalBox_cohomology_class
    (ec : ∀ p, p ∈ (e p).source) (p : Y)
    (A : (dualQ (normalTubePair Y T)).homology 2)
    (same : (TopPair.singularCohomologyMap
      (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 2).hom A =
        planeNormalizedClass) :
    (TopPair.singularCohomologyMap (normalBoxPair Y e G p 1) 2).hom A =
      (TopPair.singularCohomologyMap normalFirstModelProjection 2).hom
        (planeNormalizedClass) := by
  have h := (normalBoxPairH Y e G p).congr_singularCohomologyMap coeff ℚ coeff 2
  calc
    _ = (TopPair.singularCohomologyMap (normalBoxPair Y e G p 0) 2).hom A :=
      congrArg (fun f => f.hom A) h.symm
    _ = (TopPair.singularCohomologyMap normalFirstModelProjection 2).hom
        ((TopPair.singularCohomologyMap
          (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 2).hom A) := by
      rw [normalBoxPair_zero Y e G ec p,TopPair.singularCohomologyMap_comp]
      rfl
    _ = _ := congrArg _ same

/-- The actual degree-one normal-first correction used by DG04's
public cap representative law. This is the original rank-two cochain. -/
theorem normalBox_rankTwo_gauge
    (ec : ∀ p, p ∈ (e p).source) (p : Y)
    (τ : (dualQ (normalTubePair Y T)).X 2)
    (hτ : ((dualQ (normalTubePair Y T)).d 2 3).hom τ = 0)
    (same : (TopPair.singularCohomologyMap
      (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 2).hom
        (cohomologyClass2 (normalTubePair Y T) τ hτ) =
          planeNormalizedClass) :
    ∃ β : (relQ normalFirstModelPair).X 1 ⟶ coeff,
      (pairChainMap (normalBoxPair Y e G p 1)).f 2 ≫ τ =
        (pairChainMap normalFirstModelProjection).f 2 ≫
          P040DG05.planeRationalNormalized +
        (relQ normalFirstModelPair).d 2 1 ≫ β := by
  apply (cohomologyClass2_eq_iff normalFirstModelPair
    ((pairChainMap (normalBoxPair Y e G p 1)).f 2 ≫ τ)
    ((pairChainMap normalFirstModelProjection).f 2 ≫ P040DG05.planeRationalNormalized)
    (pullbackCochain2_closed _ τ hτ)
    (pullbackCochain2_closed _ _ plane_model_closed)).mp
  rw [pullbackCochain2_class (normalBoxPair Y e G p 1) τ hτ,
    pullbackCochain2_class normalFirstModelProjection _ plane_model_closed]
  exact normalBox_cohomology_class Y e G ec p _ same

#print axioms normalBoxPairH
#print axioms normalBoxPair_zero
#print axioms normalBox_rankTwo_gauge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
