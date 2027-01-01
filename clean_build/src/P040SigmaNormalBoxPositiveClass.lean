import P040SigmaNormalBoxLinear
import P040SigmaLocalCubeClasses
import P040DG11PositiveParametrization

/-! The actual normal-first box and its first-coordinate parametrization
carry the original positive literal local classes, with no normalization premise. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
open Set Function Filter CategoryTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open DG01 DG01.RationalCap DG07 PD04

variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 2))
variable (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

def boxProductChart (q : Y × Y) : OpenPartialHomeomorph (Y × Y) (V 4) :=
  PD05.convertChartModel positiveProductCoordinates ((e q.1).prod (e q.2))

include ec in
theorem boxProductChart_mem (q : Y × Y) : q ∈ (boxProductChart Y e q).source :=
  ⟨⟨ec q.1,ec q.2⟩,trivial⟩

def normalBoxAmbientMap (p : Y) : C(V 4,Y × Y) :=
  (⟨Subtype.val,continuous_subtype_val⟩ : C(T,Y × Y)).comp (normalBoxMap Y e G p 1)

theorem normalBoxAmbient_in_chart (p : Y) (v : V 4) :
    normalBoxAmbientMap Y e G p v ∈ (boxProductChart Y e (p,p)).source :=
  ⟨⟨(e p).map_target (G.base_inside p 1 _),(e p).map_target (G.second_inside p 1 _ _)⟩,trivial⟩

theorem normalBoxAmbient_avoids (p : Y) :
    MapsTo (normalBoxAmbientMap Y e G p) ({(0:V 4)}ᶜ) ({(p,p)}ᶜ) := by
  intro v hv hp
  change (normalBoxMap Y e G p 1 v).val = (p,p) at hp
  have hn : blockProj false v = 0 := by
    by_contra hn
    exact normalBox_off_normal Y e G p 1 hn
      ((congrArg Prod.fst hp).trans (congrArg Prod.snd hp).symm)
  have hb : blockProj true v = 0 := by
    by_contra hb
    exact normalBox_base_off_point Y e G p hb (congrArg Prod.fst hp)
  have h : positiveProductCoordinates.symm v = 0 := Prod.ext hn hb
  exact hv (positiveProductCoordinates.symm.injective (h.trans (map_zero _).symm))

theorem normalBox_coordinate_readback (p : Y) (v : V 4)
    (hn : clamped2 (blockProj false v) = blockProj false v)
    (hb : clamped2 (blockProj true v) = blockProj true v) :
    boxProductChart Y e (p,p) (normalBoxAmbientMap Y e G p v) -
        boxProductChart Y e (p,p) (p,p) =
      normalBoxLinear (G.radius p) (G.radius_pos p) v := by
  change positiveProductCoordinates
    (e p ((e p).symm (boxBaseCoordinate Y e p (G.radius p) 1 (blockProj true v))),
      e p ((e p).symm (boxSecondCoordinate Y e p (G.radius p) 1 (blockProj false v) (blockProj true v)))) -
      positiveProductCoordinates (e p p,e p p) = _
  have hbase : e p ((e p).symm (boxBaseCoordinate Y e p (G.radius p) 1 (blockProj true v))) =
      boxBaseCoordinate Y e p (G.radius p) 1 (blockProj true v) :=
    (e p).right_inv (G.base_inside p 1 _)
  have hsecond : e p ((e p).symm (boxSecondCoordinate Y e p (G.radius p) 1 (blockProj false v) (blockProj true v))) =
      boxSecondCoordinate Y e p (G.radius p) 1 (blockProj false v) (blockProj true v) :=
    (e p).right_inv (G.second_inside p 1 _ _)
  rw [hbase,hsecond,normalBoxLinear_read,←map_sub]
  congr 1
  apply Prod.ext <;> dsimp [boxBaseCoordinate,boxSecondCoordinate]
  · rw [hb]
    simp
  · rw [hn,hb]
    simp only [one_mul]
    abel

theorem normalBox_coordinate_window :
    ∃ U : Set (V 4), IsOpen U ∧ (0:V 4) ∈ U ∧ ∀ v ∈ U,
      clamped2 (blockProj false v) = blockProj false v ∧
      clamped2 (blockProj true v) = blockProj true v := by
  have hn : ∀ᶠ v : V 4 in 𝓝 0,
      clamped2 (blockProj false v) = blockProj false v :=
    ((blockProj false).continuous.tendsto' 0 0 rfl).eventually clamped2_eventually_id
  have hb : ∀ᶠ v : V 4 in 𝓝 0,
      clamped2 (blockProj true v) = blockProj true v :=
    ((blockProj true).continuous.tendsto' 0 0 rfl).eventually clamped2_eventually_id
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp (hn.and hb)
  exact ⟨U,ho,h0,hU⟩

theorem normalBox_original_positive4 (p : Y) :
    P040DG11.Coefficient.supportMap coeff 4 ({(0:V 4)} : Set (V 4)) ({(p,p)} : Set (Y × Y))
      (normalBoxAmbientMap Y e G p) (normalBoxAmbient_avoids Y e G p)
      ((integerToRationalRelativeH ({(0:V 4)}ᶜ) 4).hom literalFourClass) =
    PD05.primitivePointOrientation 4 literalFourClass
      (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,p) := by
  obtain ⟨U,ho,h0,hu⟩ := normalBox_coordinate_window
  apply P040DG11.positive_parametrization_rational 4 (by simp [V])
    (boxProductChart Y e) (boxProductChart_mem Y e ec) (p,p)
    (normalBoxAmbientMap Y e G p) (normalBoxAmbient_avoids Y e G p) U ho h0
    (fun v _ => normalBoxAmbient_in_chart Y e G p v)
    (normalBoxLinear (G.radius p) (G.radius_pos p)) _
    (fun v hv => normalBox_coordinate_readback Y e G p v (hu v hv).1 (hu v hv).2)
  change 0 < (normalBoxLinear (G.radius p) (G.radius_pos p)).toContinuousLinearMap.det
  rw [normalBoxLinear_coe]
  exact normalBoxDerivative_det_pos _ (G.radius_pos p)

#print axioms normalBoxAmbient_avoids
#print axioms normalBox_original_positive4
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
