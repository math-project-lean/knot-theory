import P040DG06NormalBoxGeometry
import P040DG05LiteralCap
import P040DG03ThomGauge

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
open KnotHolonomy.ContractRevision20261109
open DG01 DG01.RationalCap DG07 P040DG03 PD04

def normalFirstModelPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (V 8)) (fun v => blockProj44 false v ≠ 0)

def normalFirstModelProjection : normalFirstModelPair ⟶ SourceCapSmallConePair.ambientFourPuncturedPair :=
  subsetMap (blockProj44 false) (fun _ hv => hv)

variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (V 4))
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def normalBoxContinuous (p : Y) : C(unitInterval × V 8,T) where
  toFun z := ⟨((e p).symm (boxBaseCoordinate Y e p (G.radius p) z.1 (blockProj44 true z.2)),
      (e p).symm (boxSecondCoordinate Y e p (G.radius p) z.1 (blockProj44 false z.2) (blockProj44 true z.2))),
      G.tube_inside p z.1 (blockProj44 false z.2) (blockProj44 true z.2)⟩
  continuous_toFun := by
    have hb : Continuous (fun z : unitInterval × V 8 =>
        boxBaseCoordinate Y e p (G.radius p) z.1 (blockProj44 true z.2)) := by
      unfold boxBaseCoordinate
      exact continuous_const.add
        (((continuous_subtype_val.comp continuous_fst).mul_const (G.radius p)).smul
          (PD06.clamped4.continuous.comp ((blockProj44 true).continuous.comp continuous_snd)))
    have hn : Continuous (fun z : unitInterval × V 8 =>
        boxSecondCoordinate Y e p (G.radius p) z.1 (blockProj44 false z.2) (blockProj44 true z.2)) := by
      unfold boxSecondCoordinate
      exact hb.add ((PD06.clamped4.continuous.comp
        ((blockProj44 false).continuous.comp continuous_snd)).const_smul (G.radius p))
    exact (((e p).symm.continuousOn.comp_continuous hb (fun z => G.base_inside p z.1 _)).prodMk
      ((e p).symm.continuousOn.comp_continuous hn (fun z => G.second_inside p z.1 _ _))).subtype_mk _

def normalBoxMap (p : Y) (s : unitInterval) : C(V 8,T) :=
  (normalBoxContinuous Y e G p).comp ((ContinuousMap.const (V 8) s).prodMk (ContinuousMap.id (V 8)))

theorem normalBox_off_normal (p : Y) (s : unitInterval) :
    MapsTo (normalBoxMap Y e G p s) (fun v => blockProj44 false v ≠ 0)
      (fun q : T => q.val.1 ≠ q.val.2) := by
  intro v hv he
  have h := congrArg (e p) he
  change e p ((e p).symm (boxBaseCoordinate Y e p (G.radius p) s (blockProj44 true v))) =
    e p ((e p).symm (boxSecondCoordinate Y e p (G.radius p) s (blockProj44 false v) (blockProj44 true v))) at h
  rw [(e p).right_inv (G.base_inside p s _),
    (e p).right_inv (G.second_inside p s _ _)] at h
  have hz : G.radius p • PD06.clamped4 (blockProj44 false v) = 0 := by
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hz' : PD06.clamped4 (blockProj44 false v) = 0 :=
    (smul_eq_zero.mp hz).resolve_left (ne_of_gt (G.radius_pos p))
  exact hv ((clamped4_eq_zero_iff _).mp hz')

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
    · change (e p).symm (e p p + (((0:unitInterval):ℝ)*G.radius p) • PD06.clamped4 (blockProj44 true v)) = p
      simpa using (e p).left_inv (ec p)
    · change (e p).symm (boxSecondCoordinate Y e p (G.radius p) 0 (blockProj44 false v) (blockProj44 true v)) =
        (e p).symm (normalCoordinate Y e p (G.radius p) (blockProj44 false v))
      simp [boxSecondCoordinate,boxBaseCoordinate,normalCoordinate]

/-- Contracting the actual base coordinate reads the same Thom class as
its normal fibre in precisely the original AD08 punctured model. -/
theorem normalBox_cohomology_class
    (ec : ∀ p, p ∈ (e p).source) (p : Y)
    (A : (dualQ (normalTubePair Y T)).homology 4)
    (same : (TopPair.singularCohomologyMap
      (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 4).hom A =
        AD08.normalizedClass AD08.retainedCocycle) :
    (TopPair.singularCohomologyMap (normalBoxPair Y e G p 1) 4).hom A =
      (TopPair.singularCohomologyMap normalFirstModelProjection 4).hom
        (AD08.normalizedClass AD08.retainedCocycle) := by
  have h := (normalBoxPairH Y e G p).congr_singularCohomologyMap coeff ℚ coeff 4
  calc
    _ = (TopPair.singularCohomologyMap (normalBoxPair Y e G p 0) 4).hom A :=
      congrArg (fun f => f.hom A) h.symm
    _ = (TopPair.singularCohomologyMap normalFirstModelProjection 4).hom
        ((TopPair.singularCohomologyMap
          (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 4).hom A) := by
      rw [normalBoxPair_zero Y e G ec p,TopPair.singularCohomologyMap_comp]
      rfl
    _ = _ := congrArg _ same

/-- The actual degree-three normal-first correction used by DG04's
public cap representative law. This is the original AD08 cochain. -/
theorem normalBox_AD08_gauge
    (ec : ∀ p, p ∈ (e p).source) (p : Y)
    (τ : (dualQ (normalTubePair Y T)).X 4)
    (hτ : ((dualQ (normalTubePair Y T)).d 4 5).hom τ = 0)
    (same : (TopPair.singularCohomologyMap
      (normalFiberPair Y e (G.normalFiberGeometry Y e ec) p) 4).hom
        (cohomologyClass4 (normalTubePair Y T) τ hτ) =
          AD08.normalizedClass AD08.retainedCocycle) :
    ∃ β : (relQ normalFirstModelPair).X 3 ⟶ coeff,
      (pairChainMap (normalBoxPair Y e G p 1)).f 4 ≫ τ =
        (pairChainMap normalFirstModelProjection).f 4 ≫
          AD08.normalizedCochain AD08.retainedCocycle +
        (relQ normalFirstModelPair).d 4 3 ≫ β := by
  apply (cohomologyClass4_eq_iff normalFirstModelPair
    ((pairChainMap (normalBoxPair Y e G p 1)).f 4 ≫ τ)
    ((pairChainMap normalFirstModelProjection).f 4 ≫ AD08.normalizedCochain AD08.retainedCocycle)
    (pullbackCochain4_closed _ τ hτ)
    (pullbackCochain4_closed _ _ AD08_model_closed)).mp
  rw [pullbackCochain4_class (normalBoxPair Y e G p 1) τ hτ,
    pullbackCochain4_class normalFirstModelProjection _ AD08_model_closed,AD08_model_cohomologyClass4]
  exact normalBox_cohomology_class Y e G ec p _ same

#print axioms normalBoxPairH
#print axioms normalBoxPair_zero
#print axioms normalBox_AD08_gauge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
