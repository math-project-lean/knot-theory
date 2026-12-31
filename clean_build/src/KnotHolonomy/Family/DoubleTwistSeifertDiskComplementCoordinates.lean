import KnotHolonomy.Family.DoubleTwistSeifertPortFlattening
import KnotHolonomy.Family.DoubleTwistSeifertBandDomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Actual disk-complement coordinates and four outward escape strips

The exact selected global ambient diffeomorphism straightens the unchanged
filling disk. Signed exterior flattening is proved from actual extension
and literal shear identities, never from the nonnegative half-strip lemma.
No full band connector, knot-boundary isotopy, framing or genus is claimed.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff Interval
set_option maxHeartbeats 200000
namespace KnotHolonomy.Family.DoubleTwistSeifertDiskComplementCoordinates
open SmoothTwistBox DoubleTwistCrossingIndex DoubleTwistSeifertGlobalBridgeCut
open DoubleTwistSeifertCircles DoubleTwistSeifertGlobalFilling DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertGlobalPortRotation DoubleTwistSeifertGlobalPortSeparation
open DoubleTwistSeifertPortFlattening DoubleTwistSeifertBandDomain DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertLensFilling
open KnotHolonomy.Geometry KnotHolonomy.Dots.SharedGeometry StandardDiskManifold
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace

abbrev Plane := ℝ×ℝ

/-- The literal disk source change already proved by the actual Mobius construction. -/
def diskSourceChange (m : ℕ) (hm : 0<m) : Disk≃ₘ⟮𝓡∂ 2,𝓡∂ 2⟯ Disk :=
  DiskMobius.rotatedDiskDiffeomorph (boostCos m hm) (boostSin m hm)
    (boost_coordinates_sq m hm) (boostSin_pos m hm) (Circle.exp (-DoubleTwistSeifertGlobalFilling.beta m hm))

@[simp] theorem diskSourceChange_coe (m : ℕ) (hm : 0<m) (d : Disk) :
    (diskSourceChange m hm d:E2)=diskMap m hm (d:E2) := rfl

/-- Actual global T=A∘C⁻¹; no desired straightening equivalence is assumed. -/
def straightening (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) :
    Space≃ₘ⟮𝓘(ℝ,Space),𝓘(ℝ,Space)⟯ Space :=
  (fourDiffeomorph m hm sides 1).symm.trans (ambientMotion m hm).final

@[simp] theorem straightening_apply (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (p : Space) :
    straightening m hm sides p=(ambientMotion m hm).final (fourInverse m hm sides 1 p) := rfl

@[simp] theorem straightening_symm_apply (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (p : Space) :
    (straightening m hm sides).symm p=fourForward m hm sides 1 ((ambientMotion m hm).final.symm p) := rfl

theorem straightening_smooth (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) :
    ContDiff ℝ ∞ (straightening m hm sides:Space→Space) := (straightening m hm sides).contMDiff.contDiff

theorem straightening_symm_smooth (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) :
    ContDiff ℝ ∞ ((straightening m hm sides).symm:Space→Space) := (straightening m hm sides).symm.contMDiff.contDiff

/-- Literal standard planar disk, using actual squared Euclidean yz coordinates. -/
def baseDisk : Set Space := {q | q 0=0 ∧ (q 1-3)^2+(q 2)^2≤1}

theorem straightening_modifiedDisk (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (d : Disk) :
    straightening m hm sides (modifiedDisk m hm sides 1 d)=
      ![0,3+diskMap m hm (d:E2) 0,diskMap m hm (d:E2) 1] := by
  rw [straightening_apply]
  change (ambientMotion m hm).final (fourInverse m hm sides 1
    (fourForward m hm sides 1 (ambientFilling m hm (d:E2))))=_
  rw [fourInverse_forward,ambientFilling_apply,Diffeomorph.apply_symm_apply]

theorem straightening_disk_range (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) :
    straightening m hm sides '' range (modifiedDisk m hm sides 1)=baseDisk := by
  apply Subset.antisymm
  · rintro p ⟨q,⟨d,rfl⟩,rfl⟩
    rw [straightening_modifiedDisk]
    have hd : ‖(diskSourceChange m hm d:E2)‖≤1 := by simpa [closedD2] using (diskSourceChange m hm d).property
    have hsq := DiskMobius.norm_sq_coordinates (diskSourceChange m hm d:E2)
    rw [diskSourceChange_coe] at hd hsq
    change (0:ℝ)=0 ∧ (3+diskMap m hm (d:E2) 0-3)^2+(diskMap m hm (d:E2) 1)^2≤1
    refine ⟨rfl,?_⟩
    rw [add_sub_cancel_left]
    nlinarith [norm_nonneg (diskMap m hm (d:E2))]
  · intro p hp
    let v : E2 := WithLp.toLp 2 ![p 1-3,p 2]
    have hv : v∈closedD2 := by
      have hn : ‖v‖^2=(p 1-3)^2+(p 2)^2 := by rw [DiskMobius.norm_sq_coordinates]; rfl
      rw [closedD2,Metric.mem_closedBall,dist_zero_right]
      nlinarith [hp.2,norm_nonneg v]
    let e : Disk := ⟨v,hv⟩
    let d := (diskSourceChange m hm).symm e
    have hd : diskMap m hm (d:E2)=v := by
      rw [←diskSourceChange_coe]
      exact congrArg Subtype.val ((diskSourceChange m hm).apply_symm_apply e)
    refine ⟨modifiedDisk m hm sides 1 d,⟨d,rfl⟩,?_⟩
    rw [straightening_modifiedDisk,hd]
    ext i
    fin_cases i <;> simp [v,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,hp.1]

theorem disk_range_iff (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (p : Space) :
    p∈range (modifiedDisk m hm sides 1) ↔ straightening m hm sides p∈baseDisk := by
  constructor
  · intro hp
    rw [←straightening_disk_range m hm sides]
    exact ⟨p,hp,rfl⟩
  · intro hp
    rw [←straightening_disk_range m hm sides] at hp
    obtain ⟨q,hq,he⟩ := hp
    exact (straightening m hm sides).injective he ▸ hq

theorem disk_complement_iff (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (p : Space) :
    p∉range (modifiedDisk m hm sides 1) ↔ straightening m hm sides p 0≠0 ∨
      1<(straightening m hm sides p 1-3)^2+(straightening m hm sides p 2)^2 := by
  rw [disk_range_iff]
  simp only [baseDisk,mem_ofPred_eq,not_and_or,not_le]

/-- A literal compact container of both actual motions' supports. -/
def straighteningSupport (m : ℕ) (hm : 0<m) : Set Space := motionSupport m hm ∪ allReserves m hm

theorem straighteningSupport_isCompact (m : ℕ) (hm : 0<m) : IsCompact (straighteningSupport m hm) :=
  (motionSupport_isCompact m hm).union (allReserves_isCompact m hm)

theorem straightening_fixed_off_support (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2)
    (p : Space) (hp : p∉straighteningSupport m hm) :
    straightening m hm sides p=p ∧ (straightening m hm sides).symm p=p := by
  have hA : (ambientMotion m hm).final p=p := by
    rw [TauCeti.Diffeotopy.final_apply]
    exact ambientMotion_fixed_off_support m hm 1 p (fun h => hp (Or.inl h))
  have hAi : (ambientMotion m hm).final.symm p=p := by
    simpa only [Diffeomorph.symm_apply_apply] using (congrArg (ambientMotion m hm).final.symm hA).symm
  constructor
  · rw [straightening_apply,fourInverse_off_allReserves m hm sides 1 p (fun h => hp (Or.inr h)),hA]
  · rw [straightening_symm_apply,hAi,fourForward_off_allReserves m hm sides 1 p (fun h => hp (Or.inr h))]

private theorem derivative_injective_of_inverse (f g : Space→Space)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgf : g∘f=id) (p : Space) :
    Injective (fderiv ℝ f p) := by
  have hc : (fderiv ℝ g (f p)).comp (fderiv ℝ f p)=ContinuousLinearMap.id ℝ Space := by
    rw [←fderiv_comp p (hg.differentiable (by simp) (f p)) (hf.differentiable (by simp) p),hgf,fderiv_id]
  intro v w he
  have hd := congrArg (fderiv ℝ g (f p)) he
  simpa only [←ContinuousLinearMap.comp_apply,hc,ContinuousLinearMap.id_apply] using hd

theorem straightening_fderiv_injective (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (p : Space) :
    Injective (fderiv ℝ (straightening m hm sides:Space→Space) p) :=
  derivative_injective_of_inverse _ _ (straightening_smooth m hm sides) (straightening_symm_smooth m hm sides)
    (funext (straightening m hm sides).symm_apply_apply) p

theorem straightening_symm_fderiv_injective (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (p : Space) :
    Injective (fderiv ℝ ((straightening m hm sides).symm:Space→Space) p) :=
  derivative_injective_of_inverse _ _ (straightening_symm_smooth m hm sides) (straightening_smooth m hm sides)
    (funext (straightening m hm sides).apply_symm_apply) p


/-- Actual generic normal-coordinate sign; fixed attachment signs are a separate choice. -/
def epsilon (sides : Fin 4→Fin 2) (a : Fin 4) : ℝ := strandSign (sides a)

/-- The actual raw plane inclusion; no product/Euclidean norm equality is used. -/
def rawPlaneLinear : Plane→L[ℝ]Space :=
  ContinuousLinearMap.pi (![ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ,0])

@[simp] theorem rawPlaneLinear_apply (q : Plane) : rawPlaneLinear q=![q.1,q.2,0] := by
  ext i
  fin_cases i <;> simp [rawPlaneLinear]

theorem rawPlaneLinear_injective : Injective rawPlaneLinear := by
  intro q r he
  exact Prod.ext (congrFun he 0) (congrFun he 1)

def portPlane (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (q : Plane) : Space :=
  frame m hm a (sides a) (rawPlaneLinear q)

theorem portPlane_smooth (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    ContDiff ℝ ∞ (portPlane m hm sides a) := (frame_smooth m hm a (sides a)).comp rawPlaneLinear.contDiff

theorem portPlane_injective (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    Injective (portPlane m hm sides a) := by
  intro q r he
  exact rawPlaneLinear_injective ((frameDiffeomorph m hm a (sides a)).injective he)

theorem portPlane_fderiv_injective (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (q : Plane) :
    Injective (fderiv ℝ (portPlane m hm sides a) q) := by
  have hF := derivative_injective_of_inverse _ _ (frame_smooth m hm a (sides a))
    (frameInverse_smooth m hm a (sides a)) (funext (frameInverse_frame m hm a (sides a))) (rawPlaneLinear q)
  change Injective (fderiv ℝ ((frame m hm a (sides a))∘rawPlaneLinear) q)
  rw [fderiv_comp q ((frame_smooth m hm a (sides a)).differentiable (by simp) _)
    rawPlaneLinear.differentiableAt,rawPlaneLinear.fderiv]
  exact hF.comp rawPlaneLinear_injective

def planarStart (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (q : Plane) : Space :=
  straightening m hm sides (portPlane m hm sides a q)

theorem planarStart_smooth (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    ContDiff ℝ ∞ (planarStart m hm sides a) := (straightening_smooth m hm sides).comp (portPlane_smooth m hm sides a)

theorem planarStart_injective (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    Injective (planarStart m hm sides a) :=
  (straightening m hm sides).injective.comp (portPlane_injective m hm sides a)

theorem planarStart_fderiv_injective (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (q : Plane) :
    Injective (fderiv ℝ (planarStart m hm sides a) q) := by
  change Injective (fderiv ℝ ((straightening m hm sides:Space→Space)∘portPlane m hm sides a) q)
  rw [fderiv_comp q ((straightening_smooth m hm sides).differentiable (by simp) _)
    ((portPlane_smooth m hm sides a).differentiable (by simp) q)]
  exact (straightening_fderiv_injective m hm sides _).comp (portPlane_fderiv_injective m hm sides a q)

def escapeWidth (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : ℝ := commonWidth m hm sides/4

theorem escapeWidth_pos (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : 0<escapeWidth m hm sides :=
  div_pos (commonWidth_pos m hm sides) (by norm_num)

theorem escapeWidth_le_half_R (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    escapeWidth m hm sides≤(selectedPortData m hm sides a).shearData.R/2 := by
  dsimp [escapeWidth]
  linarith [commonWidth_pos m hm sides,commonWidth_le m hm sides a]

theorem escapeWidth_le_radius (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) :
    escapeWidth m hm sides≤safeRadius m hm/64 := by
  have hR := (selectedPortData m hm sides 0).shearData.R_normal
  have hc := commonWidth_le m hm sides 0
  dsimp [escapeWidth]
  linarith

def startDomain (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) : Set Plane :=
  Ioo (-5*portRadius m hm a/4) (5*portRadius m hm a/4) ×ˢ
    Ioo (-escapeWidth m hm sides) (escapeWidth m hm sides)

theorem startDomain_isOpen (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    IsOpen (startDomain m hm sides a) := isOpen_Ioo.prod isOpen_Ioo

theorem startDomain_subset_plateau (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    startDomain m hm sides a⊆Icc (capLower m hm a) (capUpper m hm a) ×ˢ
      Icc (-(selectedPortData m hm sides a).shearData.R/2) ((selectedPortData m hm sides a).shearData.R/2) := by
  intro q hq
  refine ⟨?_,?_⟩
  · dsimp [capLower,capUpper]
    constructor <;> linarith [hq.1.1,hq.1.2,portRadius_pos m hm a]
  · constructor <;> linarith [hq.2.1,hq.2.2,escapeWidth_le_half_R m hm sides a]

private theorem signed_plateau_subset_target {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) :
    Icc (capLower m hm a) (capUpper m hm a) ×ˢ Icc (-P.shearData.R/2) (P.shearData.R/2)⊆targetRectangle P := by
  intro q hq
  exact ⟨⟨P.c_cap.trans_le hq.1.1,hq.1.2.trans_lt P.d_cap⟩,
    ⟨by linarith [P.η_pos,P.shearData.R_graph,hq.2.1],by linarith [P.η_pos,P.shearData.R_graph,hq.2.2]⟩⟩

theorem startDomain_subset_target (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    startDomain m hm sides a⊆targetRectangle (selectedPortData m hm sides a) :=
  (startDomain_subset_plateau m hm sides a).trans (signed_plateau_subset_target _)

/-- Explicit true extension-domain gate, including negative source points outside Disk. -/
theorem signed_source_mem_extensionDomain (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈startDomain m hm sides a) :
    sourcePoint (selectedPortData m hm sides a) q∈extensionDomain m hm :=
  sourceCollar_mem_extensionDomain m hm a _ (graphSource_subset_strip m hm a
    (inverse_mem_graphSource _ q (startDomain_subset_target m hm sides a hq)))

theorem signed_rotated_source (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈startDomain m hm sides a) :
    forward m hm a (sides a) (safeRadius m hm) 1
      (ambientFilling m hm (sourcePoint (selectedPortData m hm sides a) q))=
        frame m hm a (sides a) (SupportedGraphShear.graphPoint (selectedPortData m hm sides a).h q) := by
  change rotatedPhysicalCollar m hm a (sides a) (safeRadius m hm) 1 ((selectedPortData m hm sides a).e.symm q)=_
  rw [rotatedPhysicalCollar_eq_frame,((selectedPortData m hm sides a).projection_inverse q
    (startDomain_subset_target m hm sides a hq)).2.2.1]
  rfl

private theorem signed_graph_mem_box {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (hρ : 0<ρ) (q : Plane)
    (hq : q∈Icc (capLower m hm a) (capUpper m hm a) ×ˢ Icc (-P.shearData.R/2) (P.shearData.R/2)) :
    SupportedGraphShear.graphPoint P.h q∈SupportedGraphShear.box P.shearData.yL P.shearData.yR P.shearData.R (ρ/2) := by
  have he := P.shearData.height_plateau hq
  have hh := P.shearData.height_small q
  rw [he] at hh
  change q.1∈Icc P.shearData.yL P.shearData.yR ∧ |q.2|≤P.shearData.R ∧ |P.h q|≤ρ/2
  refine ⟨⟨P.shearData.yL_between.2.le.trans hq.1.1,hq.1.2.trans P.shearData.yR_between.1.le⟩,?_,?_⟩
  · have hs : |q.2|≤P.shearData.R/2 := abs_le.mpr ⟨by linarith [hq.2.1],hq.2.2⟩
    linarith [P.shearData.R_pos]
  · linarith

/-- Actual signed ambient image seed; no Disk membership hypothesis is inserted. -/
theorem signed_source_image_mem_reserve (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈startDomain m hm sides a) :
    ambientFilling m hm (sourcePoint (selectedPortData m hm sides a) q)∈reservedTube m hm a (safeRadius m hm) := by
  apply (forward_mem_reservedTube_iff m hm a (sides a) (safeRadius m hm) 1 _).mp
  rw [signed_rotated_source m hm sides a q hq]
  exact shearBox_subset_reservedTube _ (safeRadius_pos m hm)
    ⟨_,signed_graph_mem_box _ (safeRadius_pos m hm) q (startDomain_subset_plateau m hm sides a hq),rfl⟩

/-- Negative-r flattening is newly proved from signed plateau/height/cutoff and literal shear. -/
theorem oneForward_signed_source (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈startDomain m hm sides a) :
    oneForward (selectedPortData m hm sides a) 1
      (ambientFilling m hm (sourcePoint (selectedPortData m hm sides a) q))=portPlane m hm sides a q := by
  let P := selectedPortData m hm sides a
  have he := P.shearData.height_plateau (startDomain_subset_plateau m hm sides a hq)
  have hw : P.shearData.ηw (P.h q)=1 := P.shearData.ηw_one _ (by rw [←he]; exact (P.shearData.height_small q).le)
  have hc : rotationClock (1:ℝ)=1 := Real.smoothTransition.one_of_one_le (by norm_num)
  change physicalShear P (2*1-1) (forward m hm a (sides a) (safeRadius m hm) (rotationClock 1) _)=_
  rw [hc,show (2:ℝ)*1-1=1 by norm_num,signed_rotated_source m hm sides a q hq,physicalShear,frameInverse_frame]
  change frame m hm a (sides a) (SupportedGraphShear.shear P.shearData.H P.shearData.ηw 1 (SupportedGraphShear.graphPoint P.h q))=_
  congr 1
  ext i
  fin_cases i <;> simp [SupportedGraphShear.shear,SupportedGraphShear.fiber,SupportedGraphShear.graphPoint,
    he,hw,Real.smoothTransition.one_of_one_le (le_refl (1:ℝ)),rawPlaneLinear_apply]

theorem fourForward_signed_source (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈startDomain m hm sides a) :
    fourForward m hm sides 1 (ambientFilling m hm (sourcePoint (selectedPortData m hm sides a) q))=portPlane m hm sides a q := by
  rw [fourForward_on_reservedTube m hm sides a 1 _ (signed_source_image_mem_reserve m hm sides a q hq)]
  exact oneForward_signed_source m hm sides a q hq

theorem signed_start_formula (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈startDomain m hm sides a) :
    planarStart m hm sides a q=baseAmbient m hm (sourcePoint (selectedPortData m hm sides a) q) := by
  rw [planarStart,←fourForward_signed_source m hm sides a q hq,straightening_apply,fourInverse_forward]
  exact (ambientMotion m hm).final.apply_symm_apply _

theorem planarStart_zero (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈startDomain m hm sides a) : planarStart m hm sides a q 0=0 := by
  rw [signed_start_formula m hm sides a q hq,baseAmbient_apply]
  rfl

private theorem diskMap_mem_closedD2_iff (m : ℕ) (hm : 0<m) (p : E2) (hp : p∈extensionDomain m hm) :
    diskMap m hm p∈closedD2 ↔ p∈closedD2 := by
  change DiskMobius.map (boostCos m hm) (boostSin m hm)
    (DiskMobius.rotation (Circle.exp (-DoubleTwistSeifertGlobalFilling.beta m hm)) p)∈closedD2 ↔ _
  rw [DiskMobius.map_mem_closedD2_iff _ _ (boost_coordinates_sq m hm) (boostSin_pos m hm) _ hp]
  simp only [closedD2,Metric.mem_closedBall,dist_zero_right,DiskMobius.rotation_norm]

theorem planarStart_radius_le_iff (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈startDomain m hm sides a) :
    (planarStart m hm sides a q 1-3)^2+(planarStart m hm sides a q 2)^2≤1 ↔ 0≤q.2 := by
  let p := sourcePoint (selectedPortData m hm sides a) q
  rw [signed_start_formula m hm sides a q hq,baseAmbient_apply]
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_two,add_sub_cancel_left]
  have hn := DiskMobius.norm_sq_coordinates (diskMap m hm p)
  have hs : (diskMap m hm p 0)^2+(diskMap m hm p 1)^2≤1 ↔ diskMap m hm p∈closedD2 := by
    rw [closedD2,Metric.mem_closedBall,dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg (diskMap m hm p)]
  exact hs.trans ((diskMap_mem_closedD2_iff m hm p (signed_source_mem_extensionDomain m hm sides a q hq)).trans
    (sourcePoint_closedD2_iff _ q (startDomain_subset_target m hm sides a hq)))


/-- Literal scalar transition and ONE global primitive, not per-order local extensions. -/
def escapeAlpha (σ t : ℝ) : ℝ := Real.smoothTransition ((t-σ/4)/(σ/4))
def escapeIntegral (σ t : ℝ) : ℝ := ∫ u in 0..t, escapeAlpha σ u
def escapeRadial (σ t : ℝ) : ℝ := escapeIntegral σ t-t
def escapeDepth (σ : ℝ) : ℝ := σ/2-escapeIntegral σ (σ/2)

theorem escapeAlpha_smooth (σ : ℝ) : ContDiff ℝ ∞ (escapeAlpha σ) :=
  (Real.smoothTransition.contDiff (n:=(⊤:ℕ∞))).comp ((contDiff_id.sub contDiff_const).div_const _)

theorem escapeAlpha_bounds (σ t : ℝ) : 0≤escapeAlpha σ t ∧ escapeAlpha σ t≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem escapeAlpha_zero (σ : ℝ) (hσ : 0<σ) (t : ℝ) (ht : t≤σ/4) : escapeAlpha σ t=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))

theorem escapeAlpha_one (σ : ℝ) (hσ : 0<σ) (t : ℝ) (ht : σ/2≤t) : escapeAlpha σ t=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity : 0<σ/4)).mpr
  linarith

theorem escapeIntegral_hasDerivAt (σ t : ℝ) : HasDerivAt (escapeIntegral σ) (escapeAlpha σ t) t :=
  intervalIntegral.integral_hasDerivAt_right ((escapeAlpha_smooth σ).continuous.intervalIntegrable 0 t)
    (escapeAlpha_smooth σ).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    (escapeAlpha_smooth σ).continuous.continuousAt

theorem escapeIntegral_deriv (σ t : ℝ) : deriv (escapeIntegral σ) t=escapeAlpha σ t :=
  (escapeIntegral_hasDerivAt σ t).deriv

theorem escapeIntegral_smooth (σ : ℝ) : ContDiff ℝ ∞ (escapeIntegral σ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (escapeIntegral_hasDerivAt σ t).differentiableAt,?_⟩
  rw [show deriv (escapeIntegral σ)=escapeAlpha σ from funext (escapeIntegral_deriv σ)]
  exact escapeAlpha_smooth σ

theorem escapeRadial_smooth (σ : ℝ) : ContDiff ℝ ∞ (escapeRadial σ) :=
  (escapeIntegral_smooth σ).sub contDiff_id

theorem escapeRadial_hasDerivAt (σ t : ℝ) : HasDerivAt (escapeRadial σ) (escapeAlpha σ t-1) t :=
  (escapeIntegral_hasDerivAt σ t).sub (hasDerivAt_id t)

theorem escapeRadial_deriv (σ t : ℝ) : deriv (escapeRadial σ) t=escapeAlpha σ t-1 :=
  (escapeRadial_hasDerivAt σ t).deriv

theorem escapeRadial_antitone (σ : ℝ) : Antitone (escapeRadial σ) := by
  apply antitone_of_deriv_nonpos ((escapeRadial_smooth σ).differentiable (by simp))
  intro t
  rw [escapeRadial_deriv]
  linarith [(escapeAlpha_bounds σ t).2]

@[simp] theorem escapeIntegral_zero (σ : ℝ) : escapeIntegral σ 0=0 := by simp [escapeIntegral]
@[simp] theorem escapeRadial_zero (σ : ℝ) : escapeRadial σ 0=0 := by simp [escapeRadial]

theorem escapeIntegral_nonneg (σ t : ℝ) (ht : 0≤t) : 0≤escapeIntegral σ t :=
  intervalIntegral.integral_nonneg_of_forall ht (fun u => (escapeAlpha_bounds σ u).1)

theorem escapeIntegral_of_le_quarter (σ : ℝ) (hσ : 0<σ) (t : ℝ) (ht : t≤σ/4) : escapeIntegral σ t=0 := by
  change (∫ u in 0..t, escapeAlpha σ u)=0
  have he : (∫ u in 0..t, escapeAlpha σ u)=∫ u in 0..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact escapeAlpha_zero σ hσ u (hu.2.trans (max_le (by positivity) ht))
  simpa using he

theorem escapeRadial_of_le_quarter (σ : ℝ) (hσ : 0<σ) (t : ℝ) (ht : t≤σ/4) : escapeRadial σ t=-t := by
  rw [escapeRadial,escapeIntegral_of_le_quarter σ hσ t ht,zero_sub]

theorem escapeIntegral_tail (σ : ℝ) (hσ : 0<σ) (t : ℝ) (ht : σ/2≤t) :
    escapeIntegral σ t=escapeIntegral σ (σ/2)+(t-σ/2) := by
  have he : (∫ u in (σ/2)..t,escapeAlpha σ u)=t-σ/2 := by
    calc
      _ = ∫ u in (σ/2)..t,(1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le ht] at hu
        exact escapeAlpha_one σ hσ u hu.1
      _ = _ := by simp
  dsimp [escapeIntegral]
  rw [←intervalIntegral.integral_add_adjacent_intervals
    ((escapeAlpha_smooth σ).continuous.intervalIntegrable 0 (σ/2))
    ((escapeAlpha_smooth σ).continuous.intervalIntegrable (σ/2) t),he]

theorem escapeRadial_tail (σ : ℝ) (hσ : 0<σ) (t : ℝ) (ht : σ/2≤t) :
    escapeRadial σ t=escapeRadial σ (σ/2) := by
  simp only [escapeRadial,escapeIntegral_tail σ hσ t ht]
  ring

theorem escapeRadial_bounds (σ : ℝ) (hσ : 0<σ) (t : ℝ) (ht : 0≤t) :
    -σ/2≤escapeRadial σ t ∧ escapeRadial σ t≤0 := by
  have hbase : -σ/2≤escapeRadial σ (σ/2) := by
    have hn := escapeIntegral_nonneg σ (σ/2) (by positivity)
    dsimp [escapeRadial]
    linarith
  refine ⟨?_,?_⟩
  · by_cases hh : t≤σ/2
    · exact hbase.trans (escapeRadial_antitone σ hh)
    · rw [escapeRadial_tail σ hσ t (le_of_lt (not_le.mp hh))]
      exact hbase
  · simpa only [escapeRadial_zero] using escapeRadial_antitone σ ht

theorem escapeRadial_neg (σ : ℝ) (hσ : 0<σ) (t : ℝ) (ht : 0<t) : escapeRadial σ t<0 := by
  by_cases hh : t≤σ/4
  · rw [escapeRadial_of_le_quarter σ hσ t hh]
    linarith
  · have hm := escapeRadial_antitone σ (le_of_lt (not_le.mp hh))
    rw [escapeRadial_of_le_quarter σ hσ (σ/4) le_rfl] at hm
    linarith

theorem escapeDepth_bounds (σ : ℝ) (hσ : 0<σ) : σ/4≤escapeDepth σ ∧ escapeDepth σ≤σ/2 := by
  have hm := escapeRadial_antitone σ (show σ/4≤σ/2 by linarith)
  rw [escapeRadial_of_le_quarter σ hσ (σ/4) le_rfl] at hm
  have hn := escapeIntegral_nonneg σ (σ/2) (by positivity)
  dsimp [escapeDepth,escapeRadial] at *
  constructor <;> linarith

theorem escape_profile_recover (σ t : ℝ) : escapeIntegral σ t-escapeRadial σ t=t := by
  unfold escapeRadial
  ring

theorem escape_profile_tail (σ : ℝ) (hσ : 0<σ) (t : ℝ) (ht : σ/2≤t) :
    escapeRadial σ t=-escapeDepth σ ∧ escapeIntegral σ t=t-escapeDepth σ := by
  rw [escapeRadial_tail σ hσ t ht,escapeIntegral_tail σ hσ t ht]
  dsimp [escapeRadial,escapeDepth]
  constructor <;> ring

def escapeDomain (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) : Set Plane :=
  Ioo (-5*portRadius m hm a/4) (5*portRadius m hm a/4) ×ˢ Ioi (-escapeWidth m hm sides/8)

theorem escapeDomain_isOpen (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    IsOpen (escapeDomain m hm sides a) := isOpen_Ioo.prod isOpen_Ioi

theorem escape_profile_mem_startDomain (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈escapeDomain m hm sides a) :
    (q.1,escapeRadial (escapeWidth m hm sides) q.2)∈startDomain m hm sides a := by
  have hσ := escapeWidth_pos m hm sides
  refine ⟨hq.1,?_⟩
  by_cases ht : 0≤q.2
  · have hb := escapeRadial_bounds _ hσ q.2 ht
    constructor <;> linarith [hb.1,hb.2]
  · rw [escapeRadial_of_le_quarter _ hσ q.2 (by linarith)]
    change -escapeWidth m hm sides < -q.2 ∧ -q.2 < escapeWidth m hm sides
    have htq : -escapeWidth m hm sides/8 < q.2 := hq.2
    constructor <;> linarith

/-- The actual first-coordinate normal direction in the standard-disk coordinates. -/
def normalLinear : ℝ→L[ℝ]Space := ContinuousLinearMap.pi (![ContinuousLinearMap.id ℝ ℝ,0,0])

@[simp] theorem normalLinear_apply (u : ℝ) : normalLinear u=![u,0,0] := by
  ext i
  fin_cases i <;> simp [normalLinear]

/-- Actual globally smooth base-normal escape, generally not a physical vertical ray. -/
def escapeBeforeInverse (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (q : Plane) : Space :=
  planarStart m hm sides a (q.1,escapeRadial (escapeWidth m hm sides) q.2)+
    normalLinear (escapeIntegral (escapeWidth m hm sides) q.2)

def escape (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (q : Plane) : Space :=
  (straightening m hm sides).symm (escapeBeforeInverse m hm sides a q)

theorem escapeBeforeInverse_smooth (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    ContDiff ℝ ∞ (escapeBeforeInverse m hm sides a) := by
  have hp : ContDiff ℝ ∞ (fun q : Plane => planarStart m hm sides a (q.1,escapeRadial (escapeWidth m hm sides) q.2)) :=
    (planarStart_smooth m hm sides a).comp
      (contDiff_fst.prodMk ((escapeRadial_smooth (escapeWidth m hm sides)).comp contDiff_snd))
  have hn : ContDiff ℝ ∞ (fun q : Plane => normalLinear (escapeIntegral (escapeWidth m hm sides) q.2)) :=
    normalLinear.contDiff.comp ((escapeIntegral_smooth _).comp contDiff_snd)
  exact hp.add hn

theorem escape_smooth (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) : ContDiff ℝ ∞ (escape m hm sides a) :=
  (straightening_symm_smooth m hm sides).comp (escapeBeforeInverse_smooth m hm sides a)

theorem straightening_escape (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (q : Plane) :
    straightening m hm sides (escape m hm sides a q)=escapeBeforeInverse m hm sides a q :=
  (straightening m hm sides).apply_symm_apply _

theorem escape_near_axis (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (y t : ℝ)
    (ht : t≤escapeWidth m hm sides/4) : escape m hm sides a (y,t)=portPlane m hm sides a (y,-t) := by
  have hσ := escapeWidth_pos m hm sides
  rw [escape,escapeBeforeInverse,escapeRadial_of_le_quarter _ hσ t ht,escapeIntegral_of_le_quarter _ hσ t ht]
  simp only [map_zero,add_zero,planarStart,Diffeomorph.symm_apply_apply]

@[simp] theorem escape_axis (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (y : ℝ) :
    escape m hm sides a (y,0)=portGraph m hm a y := by
  rw [escape_near_axis m hm sides a y 0 (div_pos (escapeWidth_pos m hm sides) (by norm_num)).le,
    portPlane,rawPlaneLinear_apply]
  simp only [neg_zero]
  exact frame_axis m hm a (sides a) y


theorem escapeBeforeInverse_zero (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈escapeDomain m hm sides a) :
    escapeBeforeInverse m hm sides a q 0=escapeIntegral (escapeWidth m hm sides) q.2 := by
  rw [escapeBeforeInverse]
  simp only [Pi.add_apply,normalLinear_apply,Matrix.cons_val_zero,
    planarStart_zero m hm sides a _ (escape_profile_mem_startDomain m hm sides a q hq),zero_add]

@[simp] theorem escapeBeforeInverse_one (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (q : Plane) :
    escapeBeforeInverse m hm sides a q 1=planarStart m hm sides a (q.1,escapeRadial (escapeWidth m hm sides) q.2) 1 := by
  simp [escapeBeforeInverse]

@[simp] theorem escapeBeforeInverse_two (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (q : Plane) :
    escapeBeforeInverse m hm sides a q 2=planarStart m hm sides a (q.1,escapeRadial (escapeWidth m hm sides) q.2) 2 := by
  simp [escapeBeforeInverse]

theorem escape_injOn (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    InjOn (escape m hm sides a) (escapeDomain m hm sides a) := by
  intro q hq r hr he
  have hb := congrArg (straightening m hm sides) he
  rw [straightening_escape,straightening_escape] at hb
  have hl := congrFun hb 0
  rw [escapeBeforeInverse_zero m hm sides a q hq,escapeBeforeInverse_zero m hm sides a r hr] at hl
  have hp : planarStart m hm sides a (q.1,escapeRadial (escapeWidth m hm sides) q.2)=
      planarStart m hm sides a (r.1,escapeRadial (escapeWidth m hm sides) r.2) := by
    ext i
    fin_cases i
    · change planarStart m hm sides a (q.1,escapeRadial (escapeWidth m hm sides) q.2) 0 =
        planarStart m hm sides a (r.1,escapeRadial (escapeWidth m hm sides) r.2) 0
      rw [planarStart_zero m hm sides a _ (escape_profile_mem_startDomain m hm sides a q hq),
        planarStart_zero m hm sides a _ (escape_profile_mem_startDomain m hm sides a r hr)]
    · change planarStart m hm sides a (q.1,escapeRadial (escapeWidth m hm sides) q.2) 1 =
        planarStart m hm sides a (r.1,escapeRadial (escapeWidth m hm sides) r.2) 1
      simpa only [escapeBeforeInverse_one] using congrFun hb 1
    · change planarStart m hm sides a (q.1,escapeRadial (escapeWidth m hm sides) q.2) 2 =
        planarStart m hm sides a (r.1,escapeRadial (escapeWidth m hm sides) r.2) 2
      simpa only [escapeBeforeInverse_two] using congrFun hb 2
  have hpr := planarStart_injective m hm sides a hp
  have hY := congrArg (fun x : Plane => x.1) hpr
  have hR := congrArg (fun x : Plane => x.2) hpr
  change q.1 = r.1 at hY
  change escapeRadial (escapeWidth m hm sides) q.2 = escapeRadial (escapeWidth m hm sides) r.2 at hR
  apply Prod.ext hY
  rw [←escape_profile_recover (escapeWidth m hm sides) q.2,
    ←escape_profile_recover (escapeWidth m hm sides) r.2,hl,hR]

theorem escapeSource_axis_mem_disk (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (y : ℝ) (hy : |y|≤portRadius m hm a) : escape m hm sides a (y,0)∈range (modifiedDisk m hm sides 1) := by
  have hyI : y∈portInterval m hm a := by
    have ha := abs_le.mp hy
    change -(3*portRadius m hm a/2) ≤ y ∧ y ≤ 3*portRadius m hm a/2
    constructor <;> linarith [ha.1,ha.2,portRadius_pos m hm a]
  rw [escape_axis]
  refine ⟨boundaryCircle (portSource m hm a y),?_⟩
  rw [modifiedDisk_boundary]
  exact portSource_eq m hm a y (portInterval_subset_neighborhood m hm a hyI)

theorem escape_disk_intersection_iff (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (y t : ℝ) (hy : |y|≤portRadius m hm a) (ht : 0≤t) :
    escape m hm sides a (y,t)∈range (modifiedDisk m hm sides 1) ↔ t=0 := by
  constructor
  · intro hd
    by_contra hz
    have hpos : 0<t := lt_of_le_of_ne ht (fun he => hz he.symm)
    have hq : (y,t)∈escapeDomain m hm sides a := by
      change (-5*portRadius m hm a/4 < y ∧ y < 5*portRadius m hm a/4) ∧ -escapeWidth m hm sides/8 < t
      have ha := abs_le.mp hy
      exact ⟨⟨by linarith [ha.1,portRadius_pos m hm a],by linarith [ha.2,portRadius_pos m hm a]⟩,
        by linarith [escapeWidth_pos m hm sides,ht]⟩
    have hr := escapeRadial_neg (escapeWidth m hm sides) (escapeWidth_pos m hm sides) t hpos
    have hf := planarStart_radius_le_iff m hm sides a _ (escape_profile_mem_startDomain m hm sides a (y,t) hq)
    have hgt : 1<(planarStart m hm sides a (y,escapeRadial (escapeWidth m hm sides) t) 1-3)^2+
        (planarStart m hm sides a (y,escapeRadial (escapeWidth m hm sides) t) 2)^2 := by
      exact lt_of_not_ge (fun h => hr.not_ge (hf.mp h))
    have hc : escape m hm sides a (y,t)∉range (modifiedDisk m hm sides 1) := by
      apply (disk_complement_iff m hm sides _).mpr
      right
      rw [straightening_escape,escapeBeforeInverse_one,escapeBeforeInverse_two]
      exact hgt
    exact hc hd
  · intro hz
    subst t
    exact escapeSource_axis_mem_disk m hm sides a y hy

/-- A compact signed patch in the genuine open plane chart, including the actual axis. -/
def closedStart (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) : Set Plane :=
  Icc (-portRadius m hm a) (portRadius m hm a) ×ˢ Icc (-escapeWidth m hm sides/2) 0

theorem closedStart_isCompact (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    IsCompact (closedStart m hm sides a) := isCompact_Icc.prod isCompact_Icc

theorem closedStart_subset_startDomain (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    closedStart m hm sides a⊆startDomain m hm sides a := by
  intro q hq
  exact ⟨⟨by linarith [hq.1.1,portRadius_pos m hm a],by linarith [hq.1.2,portRadius_pos m hm a]⟩,
    ⟨by linarith [hq.2.1,escapeWidth_pos m hm sides],by linarith [hq.2.2,escapeWidth_pos m hm sides]⟩⟩

theorem escape_profile_mem_closedStart (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (y t : ℝ) (hy : |y|≤portRadius m hm a) (ht : 0≤t) :
    (y,escapeRadial (escapeWidth m hm sides) t)∈closedStart m hm sides a :=
  ⟨abs_le.mp hy,escapeRadial_bounds _ (escapeWidth_pos m hm sides) t ht⟩

/-- The ORIGINAL physical signed plane patch fits its OWN real reserve. -/
theorem closedStart_portPlane_mem_reserve (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈closedStart m hm sides a) : portPlane m hm sides a q∈reservedTube m hm a (safeRadius m hm) := by
  have hp := startDomain_subset_plateau m hm sides a (closedStart_subset_startDomain m hm sides a hq)
  apply (frame_mem_reservedTube_iff m hm a (sides a) (safeRadius m hm) (rawPlaneLinear q)).mpr
  rw [rawPlaneLinear_apply]
  change q.1 ∈ supportInterval m hm a ∧ q.2^2+(0:ℝ)^2 ≤ safeRadius m hm^2
  rw [zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
  refine ⟨(selectedPortData m hm sides a).support_y_subset
    ⟨(selectedPortData m hm sides a).shearData.yL_between.2.le.trans hp.1.1,
      hp.1.2.trans (selectedPortData m hm sides a).shearData.yR_between.1.le⟩,?_⟩
  have hr : |q.2|≤escapeWidth m hm sides/2 := abs_le.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2,escapeWidth_pos m hm sides]⟩
  have hs := (sq_le_sq₀ (abs_nonneg q.2) (half_pos (escapeWidth_pos m hm sides)).le).mpr hr
  rw [sq_abs] at hs
  nlinarith [escapeWidth_le_radius m hm sides,safeRadius_pos m hm,escapeWidth_pos m hm sides]

/-- Actual centred Euclidean yz coordinates; no norm equivalence with raw Space is asserted. -/
def yzCoordinates (p : Space) : E2 := WithLp.toLp 2 ![p 1-3,p 2]

theorem yzCoordinates_smooth : ContDiff ℝ ∞ yzCoordinates := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [yzCoordinates] <;> fun_prop

/-- Projection separation is proved using the EXACT first-coordinate-zero identity. -/
theorem planarStart_yz_ne (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a b : Fin 4) (hab : a≠b)
    (q r : Plane) (hq : q∈closedStart m hm sides a) (hr : r∈closedStart m hm sides b) :
    yzCoordinates (planarStart m hm sides a q)≠yzCoordinates (planarStart m hm sides b r) := by
  intro he
  have h1 := congrArg (fun p : E2 => p 0) he
  have h2 := congrArg (fun p : E2 => p 1) he
  have hb : planarStart m hm sides a q=planarStart m hm sides b r := by
    ext i
    fin_cases i
    · change planarStart m hm sides a q 0 = planarStart m hm sides b r 0
      rw [planarStart_zero m hm sides a q (closedStart_subset_startDomain m hm sides a hq),
        planarStart_zero m hm sides b r (closedStart_subset_startDomain m hm sides b hr)]
    · change planarStart m hm sides a q 1 = planarStart m hm sides b r 1
      change planarStart m hm sides a q 1-3=planarStart m hm sides b r 1-3 at h1
      linarith
    · change planarStart m hm sides a q 2 = planarStart m hm sides b r 2
      exact h2
  have hp := (straightening m hm sides).injective hb
  exact Set.disjoint_left.mp (reservedTube_pairwise_disjoint m hm _ (safeRadius_pos m hm) le_rfl hab)
    (closedStart_portPlane_mem_reserve m hm sides a q hq)
    (hp.symm ▸ closedStart_portPlane_mem_reserve m hm sides b r hr)

theorem planarStart_yz_images_pairwise_disjoint (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) :
    Pairwise (fun a b : Fin 4 => Disjoint ((yzCoordinates∘planarStart m hm sides a) '' closedStart m hm sides a)
      ((yzCoordinates∘planarStart m hm sides b) '' closedStart m hm sides b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro p ⟨q,hq,rfl⟩ ⟨r,hr,he⟩
  exact planarStart_yz_ne m hm sides a b hab q r hq hr he.symm

def escapeSource (m : ℕ) (hm : 0<m) (a : Fin 4) (L : ℝ) : Set Plane :=
  Icc (-portRadius m hm a) (portRadius m hm a) ×ˢ Icc 0 L

theorem escapeSource_isCompact (m : ℕ) (hm : 0<m) (a : Fin 4) (L : ℝ) : IsCompact (escapeSource m hm a L) :=
  isCompact_Icc.prod isCompact_Icc

theorem escapeSource_subset_escapeDomain (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (L : ℝ) :
    escapeSource m hm a L⊆escapeDomain m hm sides a := by
  intro q hq
  exact ⟨⟨by linarith [hq.1.1,portRadius_pos m hm a],by linarith [hq.1.2,portRadius_pos m hm a]⟩,
    by
      change -escapeWidth m hm sides/8 < q.2
      linarith [hq.2.1,escapeWidth_pos m hm sides]⟩

theorem escape_closed_isEmbedding (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (L : ℝ) :
    IsEmbedding (fun q : ↥(escapeSource m hm a L) => escape m hm sides a q) := by
  have : CompactSpace ↥(escapeSource m hm a L) := isCompact_iff_compactSpace.mp (escapeSource_isCompact m hm a L)
  have hi : Injective (fun q : ↥(escapeSource m hm a L) => escape m hm sides a q) := by
    intro q r he
    exact Subtype.ext (escape_injOn m hm sides a (escapeSource_subset_escapeDomain m hm sides a L q.property)
      (escapeSource_subset_escapeDomain m hm sides a L r.property) he)
  exact (((escape_smooth m hm sides a).continuous.comp continuous_subtype_val).isClosedEmbedding hi).isEmbedding

/-- Independent times/source parameters, not merely simultaneous-time separation. -/
theorem escape_ne (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a b : Fin 4) (hab : a≠b)
    (y t z u : ℝ) (hy : |y|≤portRadius m hm a) (hz : |z|≤portRadius m hm b) (ht : 0≤t) (hu : 0≤u) :
    escape m hm sides a (y,t)≠escape m hm sides b (z,u) := by
  intro he
  have hb := congrArg (straightening m hm sides) he
  rw [straightening_escape,straightening_escape] at hb
  have h1 := congrFun hb 1
  have h2 := congrFun hb 2
  rw [escapeBeforeInverse_one,escapeBeforeInverse_one] at h1
  rw [escapeBeforeInverse_two,escapeBeforeInverse_two] at h2
  apply planarStart_yz_ne m hm sides a b hab _ _ (escape_profile_mem_closedStart m hm sides a y t hy ht)
    (escape_profile_mem_closedStart m hm sides b z u hz hu)
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [yzCoordinates,h1,h2]

theorem escape_images_pairwise_disjoint (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (L : ℝ) :
    Pairwise (fun a b : Fin 4 => Disjoint (escape m hm sides a '' escapeSource m hm a L)
      (escape m hm sides b '' escapeSource m hm b L)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro p ⟨q,hq,rfl⟩ ⟨r,hr,he⟩
  exact escape_ne m hm sides a b hab q.1 q.2 r.1 r.2 (abs_le.mpr hq.1) (abs_le.mpr hr.1) hq.2.1 hr.2.1 he.symm


/-- The coordinate derivative vanishes on the true OPEN signed plane patch. -/
theorem planarStart_fderiv_zero (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈startDomain m hm sides a) (v : Plane) :
    fderiv ℝ (planarStart m hm sides a) q v 0=0 := by
  let c := SupportedNormalTubeRotation.coordinate 0
  have he : (fun r : Plane => c (planarStart m hm sides a r)) =ᶠ[𝓝 q] (fun _ => (0:ℝ)) := by
    filter_upwards [(startDomain_isOpen m hm sides a).mem_nhds hq] with r hr
    exact planarStart_zero m hm sides a r hr
  have hd : fderiv ℝ (c∘planarStart m hm sides a) q=0 := by
    change fderiv ℝ (fun r : Plane => c (planarStart m hm sides a r)) q=0
    rw [he.fderiv_eq]
    simp
  rw [fderiv_comp q c.differentiableAt ((planarStart_smooth m hm sides a).differentiable (by simp) q),c.fderiv] at hd
  simpa only [c,ContinuousLinearMap.comp_apply,SupportedNormalTubeRotation.coordinate_apply,
    zero_apply] using congrArg (fun L : Plane→L[ℝ]ℝ => L v) hd

theorem escapeBeforeInverse_fderiv_apply (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q v : Plane) :
    fderiv ℝ (escapeBeforeInverse m hm sides a) q v=
      fderiv ℝ (planarStart m hm sides a) (q.1,escapeRadial (escapeWidth m hm sides) q.2)
        (v.1,(escapeAlpha (escapeWidth m hm sides) q.2-1)*v.2)+
      normalLinear (escapeAlpha (escapeWidth m hm sides) q.2*v.2) := by
  let σ := escapeWidth m hm sides
  let p : Plane := (q.1,escapeRadial σ q.2)
  have hr : HasFDerivAt (fun r : Plane => escapeRadial σ r.2)
      ((escapeAlpha σ q.2-1) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (escapeRadial_hasDerivAt σ q.2).comp_hasFDerivAt q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hp : HasFDerivAt (fun r : Plane => (r.1,escapeRadial σ r.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((escapeAlpha σ q.2-1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hr
  have hj : HasFDerivAt (fun r : Plane => escapeIntegral σ r.2)
      (escapeAlpha σ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (escapeIntegral_hasDerivAt σ q.2).comp_hasFDerivAt q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hb := ((planarStart_smooth m hm sides a).differentiable (by simp) p).hasFDerivAt.comp q hp
  have hn := normalLinear.hasFDerivAt.comp q hj
  have hs := hb.add hn
  change fderiv ℝ ((planarStart m hm sides a ∘ fun r : Plane => (r.1,escapeRadial σ r.2))+
    (normalLinear ∘ fun r : Plane => escapeIntegral σ r.2)) q v=_
  rw [hs.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,smul_apply,smul_eq_mul]
  rfl

theorem escapeBeforeInverse_fderiv_injective (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈escapeDomain m hm sides a) : Injective (fderiv ℝ (escapeBeforeInverse m hm sides a) q) := by
  intro v w he
  rw [escapeBeforeInverse_fderiv_apply,escapeBeforeInverse_fderiv_apply] at he
  have hp := escape_profile_mem_startDomain m hm sides a q hq
  have hz := congrFun he 0
  simp only [Pi.add_apply,planarStart_fderiv_zero m hm sides a _ hp,normalLinear_apply,
    Matrix.cons_val_zero,zero_add] at hz
  by_cases hα : escapeAlpha (escapeWidth m hm sides) q.2=0
  · have hc : fderiv ℝ (planarStart m hm sides a) (q.1,escapeRadial (escapeWidth m hm sides) q.2) (v.1,-v.2)=
        fderiv ℝ (planarStart m hm sides a) (q.1,escapeRadial (escapeWidth m hm sides) q.2) (w.1,-w.2) := by
      simpa only [hα,zero_sub,neg_one_mul,zero_mul,map_zero,add_zero] using he
    have hh := planarStart_fderiv_injective m hm sides a _ hc
    have h1 := congrArg (fun z : Plane => z.1) hh
    have h2 := congrArg (fun z : Plane => z.2) hh
    change v.1=w.1 at h1
    change -v.2 = -w.2 at h2
    exact Prod.ext h1 (neg_injective h2)
  · have h2 : v.2=w.2 := mul_left_cancel₀ hα hz
    rw [h2] at he
    have hh := planarStart_fderiv_injective m hm sides a _ (add_right_cancel he)
    have h1 := congrArg (fun z : Plane => z.1) hh
    change v.1=w.1 at h1
    exact Prod.ext h1 h2

theorem escape_fderiv_apply (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) (q v : Plane) :
    fderiv ℝ (escape m hm sides a) q v=
      fderiv ℝ ((straightening m hm sides).symm:Space→Space) (escapeBeforeInverse m hm sides a q)
        (fderiv ℝ (escapeBeforeInverse m hm sides a) q v) := by
  change fderiv ℝ (((straightening m hm sides).symm:Space→Space)∘escapeBeforeInverse m hm sides a) q v=_
  rw [fderiv_comp q ((straightening_symm_smooth m hm sides).differentiable (by simp) _)
    ((escapeBeforeInverse_smooth m hm sides a).differentiable (by simp) q)]
  rfl

/-- Genuine actual rank2; no desired immersion-normal-form field is assumed. -/
theorem escape_fderiv_injective (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈escapeDomain m hm sides a) : Injective (fderiv ℝ (escape m hm sides a) q) := by
  intro v w he
  rw [escape_fderiv_apply,escape_fderiv_apply] at he
  exact escapeBeforeInverse_fderiv_injective m hm sides a q hq
    (straightening_symm_fderiv_injective m hm sides _ he)

/-- Four actual compact base-plane start images. -/
def planarStartImages (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : Set Space :=
  ⋃ a : Fin 4, planarStart m hm sides a '' closedStart m hm sides a

theorem planarStartImages_isCompact (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) :
    IsCompact (planarStartImages m hm sides) :=
  isCompact_iUnion (fun a => (closedStart_isCompact m hm sides a).image (planarStart_smooth m hm sides a).continuous)

private theorem exists_coordinate_bound (K : Set Space) (hK : IsCompact K) :
    ∃ Z : ℝ, 0<Z ∧ ∀ p∈K, ∀ i : Fin 3, |p i|≤Z := by
  obtain ⟨Z,hZ,hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨Z,hZ,?_⟩
  intro p hp i
  have hc : |p i|≤‖p‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i
  exact hc.trans (hbound p hp)

/-- Chosen from a proved compact-support bound, not an input certificate. -/
def supportBound (m : ℕ) (hm : 0<m) : ℝ :=
  (exists_coordinate_bound _ (straighteningSupport_isCompact m hm)).choose

theorem supportBound_pos (m : ℕ) (hm : 0<m) : 0<supportBound m hm :=
  (exists_coordinate_bound _ (straighteningSupport_isCompact m hm)).choose_spec.1

theorem supportBound_spec (m : ℕ) (hm : 0<m) (p : Space) (hp : p∈straighteningSupport m hm) (i : Fin 3) :
    |p i|≤supportBound m hm :=
  (exists_coordinate_bound _ (straighteningSupport_isCompact m hm)).choose_spec.2 p hp i

def startBound (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : ℝ :=
  (exists_coordinate_bound _ (planarStartImages_isCompact m hm sides)).choose

theorem startBound_pos (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : 0<startBound m hm sides :=
  (exists_coordinate_bound _ (planarStartImages_isCompact m hm sides)).choose_spec.1

theorem startBound_spec (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈closedStart m hm sides a) (i : Fin 3) :
    |planarStart m hm sides a q i|≤startBound m hm sides := by
  apply (exists_coordinate_bound _ (planarStartImages_isCompact m hm sides)).choose_spec.2
  exact mem_iUnion.mpr ⟨a,mem_image_of_mem _ hq⟩

theorem modifiedDisk_isCompact_range (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) :
    IsCompact (range (modifiedDisk m hm sides 1)) := by
  simpa only [image_univ] using isCompact_univ.image (modifiedDisk_isSmoothEmbedding m hm sides 1).2.continuous

def modifiedDiskBound (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : ℝ :=
  (exists_coordinate_bound _ (modifiedDisk_isCompact_range m hm sides)).choose

theorem modifiedDiskBound_pos (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : 0<modifiedDiskBound m hm sides :=
  (exists_coordinate_bound _ (modifiedDisk_isCompact_range m hm sides)).choose_spec.1

theorem modifiedDiskBound_spec (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (d : Disk) (i : Fin 3) :
    |modifiedDisk m hm sides 1 d i|≤modifiedDiskBound m hm sides :=
  (exists_coordinate_bound _ (modifiedDisk_isCompact_range m hm sides)).choose_spec.2 _ (mem_range_self d) i

theorem straightening_fixed_of_coordinate_gt (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2)
    (p : Space) (i : Fin 3) (hp : supportBound m hm < |p i|) :
    straightening m hm sides p=p ∧ (straightening m hm sides).symm p=p :=
  straightening_fixed_off_support m hm sides p (fun h => (not_lt_of_ge (supportBound_spec m hm p h i)) hp)

/-- Bound for the WHOLE unbounded-time escape. -/
def escapeHeightBound (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : ℝ := supportBound m hm+startBound m hm sides

theorem escapeHeightBound_pos (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : 0<escapeHeightBound m hm sides :=
  add_pos (supportBound_pos m hm) (startBound_pos m hm sides)

theorem escape_height_bound (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (y t : ℝ) (hy : |y|≤portRadius m hm a) (ht : 0≤t) :
    |escape m hm sides a (y,t) 2|≤escapeHeightBound m hm sides := by
  by_cases he : escape m hm sides a (y,t)∈straighteningSupport m hm
  · exact (supportBound_spec m hm _ he 2).trans (le_add_of_nonneg_right (startBound_pos m hm sides).le)
  · have hi := (straightening_fixed_off_support m hm sides _ he).1
    rw [straightening_escape] at hi
    have hz := congrFun hi 2
    rw [escapeBeforeInverse_two] at hz
    rw [←hz]
    exact (startBound_spec m hm sides a _ (escape_profile_mem_closedStart m hm sides a y t hy ht) 2).trans
      (le_add_of_nonneg_left (supportBound_pos m hm).le)

/-- Actual height above the disk, support and all four entire escapes. -/
def highHeight (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : ℝ :=
  modifiedDiskBound m hm sides+escapeHeightBound m hm sides+supportBound m hm+4

theorem highHeight_bounds (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) :
    3<highHeight m hm sides ∧ modifiedDiskBound m hm sides<highHeight m hm sides-1 ∧
    escapeHeightBound m hm sides<highHeight m hm sides-1 ∧ supportBound m hm<highHeight m hm sides-1 := by
  dsimp [highHeight]
  have hd := modifiedDiskBound_pos m hm sides
  have he := escapeHeightBound_pos m hm sides
  have hs := supportBound_pos m hm
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem constantRibbon_height_lower (m : ℕ) (hm : 0<m) (b : Fin 2) (H : ℝ)
    (x : E2) (hx : x∈boxBandSource m) : H-1≤constantRibbon m hm b H x 2 := by
  have hβ := splitBeta_mem_Icc m hm (x 0)
  have haβ : |splitBeta m hm (x 0)|≤1 := abs_le.mpr ⟨by linarith [hβ.1],hβ.2⟩
  have hbs : |splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0))|≤1 := by
    rw [abs_mul]
    exact (mul_le_mul haβ (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hu : |x 1*(splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0)))|≤1 := by
    rw [abs_mul]
    exact (mul_le_mul hx.2 hbs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  change H-1 ≤ physicalTranslation m b 2+(H+x 1*(splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0))))
  rw [physicalTranslation_height]
  linarith [(abs_le.mp hu).1]

theorem constantRibbon_clock_bounds (m : ℕ) (hm : 0<m) (b : Fin 2) (H : ℝ)
    (x : E2) (hx : x∈boxBandSource m) : constantRibbon m hm b H x 0≤2*DoubleTwistLayout.width m+4 := by
  change physicalTranslation m b 0+x 0 ≤ _
  fin_cases b
  · change 1+x 0≤_
    linarith [hx.1.2,DoubleTwistLayout.width_ge_two m]
  · change DoubleTwistLayout.width m+5+x 0≤_
    linarith [hx.1.2]

theorem highBand_fixed (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (b : Fin 2)
    (x : E2) (hx : x∈boxBandSource m) :
    straightening m hm sides (constantRibbon m hm b (highHeight m hm sides) x)=constantRibbon m hm b (highHeight m hm sides) x ∧
    (straightening m hm sides).symm (constantRibbon m hm b (highHeight m hm sides) x)=constantRibbon m hm b (highHeight m hm sides) x := by
  apply straightening_fixed_of_coordinate_gt m hm sides _ 2
  exact lt_of_lt_of_le (highHeight_bounds m hm sides).2.2.2
    ((constantRibbon_height_lower m hm b _ x hx).trans (le_abs_self _))

theorem highBand_disjoint_disk (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (b : Fin 2) :
    Disjoint (constantRibbon m hm b (highHeight m hm sides) '' boxBandSource m) (range (modifiedDisk m hm sides 1)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨x,hx,rfl⟩ ⟨d,hd⟩
  have hH := constantRibbon_height_lower m hm b (highHeight m hm sides) x hx
  have hM := (le_abs_self _).trans (modifiedDiskBound_spec m hm sides d 2)
  have he := congrFun hd 2
  linarith [(highHeight_bounds m hm sides).2.1]

theorem highBand_ne_escape (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (b : Fin 2)
    (x : E2) (hx : x∈boxBandSource m) (a : Fin 4) (y t : ℝ)
    (hy : |y|≤portRadius m hm a) (ht : 0≤t) :
    constantRibbon m hm b (highHeight m hm sides) x≠escape m hm sides a (y,t) := by
  intro he
  have hH := constantRibbon_height_lower m hm b (highHeight m hm sides) x hx
  have hE := (le_abs_self _).trans (escape_height_bound m hm sides a y t hy ht)
  have h := congrFun he 2
  linarith [(highHeight_bounds m hm sides).2.2.1]

theorem highBand_disjoint_escape (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (b : Fin 2) (a : Fin 4) (L : ℝ) :
    Disjoint (constantRibbon m hm b (highHeight m hm sides) '' boxBandSource m) (escape m hm sides a '' escapeSource m hm a L) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨x,hx,rfl⟩ ⟨q,hq,he⟩
  exact highBand_ne_escape m hm sides b x hx a q.1 q.2 (abs_le.mpr hq.1) hq.2.1 he.symm

theorem highLens_fixed (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (c : LensIndex m) (d : Disk) :
    straightening m hm sides (lensSpaceDisk m hm c (highHeight m hm sides) d)=lensSpaceDisk m hm c (highHeight m hm sides) d ∧
    (straightening m hm sides).symm (lensSpaceDisk m hm c (highHeight m hm sides) d)=lensSpaceDisk m hm c (highHeight m hm sides) d := by
  obtain ⟨x,hx,he⟩ := lensSpaceDisk_image_subset_boxBand m hm c (highHeight m hm sides) (mem_range_self d)
  rw [←he]
  exact highBand_fixed m hm sides c.1 x hx

theorem highLens_disjoint_disk (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (c : LensIndex m) :
    Disjoint (range (lensSpaceDisk m hm c (highHeight m hm sides))) (range (modifiedDisk m hm sides 1)) :=
  (highBand_disjoint_disk m hm sides c.1).mono_left (lensSpaceDisk_image_subset_boxBand m hm c _)

theorem highLens_disjoint_escape (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (c : LensIndex m) (a : Fin 4) (L : ℝ) :
    Disjoint (range (lensSpaceDisk m hm c (highHeight m hm sides))) (escape m hm sides a '' escapeSource m hm a L) :=
  (highBand_disjoint_escape m hm sides c.1 a L).mono_left (lensSpaceDisk_image_subset_boxBand m hm c _)

/-- Actual far-normal staging time chosen from the real support coordinate bound. -/
def stagingTime (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) : ℝ :=
  escapeWidth m hm sides+supportBound m hm+2*DoubleTwistLayout.width m+10

theorem stagingTime_bounds (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) :
    escapeWidth m hm sides/2≤stagingTime m hm sides ∧
    supportBound m hm<stagingTime m hm sides-escapeDepth (escapeWidth m hm sides) ∧
    2*DoubleTwistLayout.width m+4<stagingTime m hm sides-escapeDepth (escapeWidth m hm sides) := by
  have hσ := escapeWidth_pos m hm sides
  have hs := supportBound_pos m hm
  have hw := DoubleTwistLayout.width_ge_two m
  have hd := escapeDepth_bounds _ hσ
  dsimp [stagingTime]
  constructor
  · linarith
  constructor <;> linarith [hd.2]

/-- Literal staging cross section; not an old high-band endpoint. -/
theorem escape_staging_formula (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (y : ℝ) (hy : |y|≤portRadius m hm a) :
    escape m hm sides a (y,stagingTime m hm sides) =
      ![stagingTime m hm sides-escapeDepth (escapeWidth m hm sides),
        planarStart m hm sides a (y,-escapeDepth (escapeWidth m hm sides)) 1,
        planarStart m hm sides a (y,-escapeDepth (escapeWidth m hm sides)) 2] := by
  have ht : 0≤stagingTime m hm sides := (half_pos (escapeWidth_pos m hm sides)).le.trans (stagingTime_bounds m hm sides).1
  have hq : (y,stagingTime m hm sides)∈escapeDomain m hm sides a :=
    escapeSource_subset_escapeDomain m hm sides a (stagingTime m hm sides) ⟨abs_le.mp hy,⟨ht,le_rfl⟩⟩
  have hp := escape_profile_tail _ (escapeWidth_pos m hm sides) (stagingTime m hm sides) (stagingTime_bounds m hm sides).1
  have hx := escapeBeforeInverse_zero m hm sides a _ hq
  rw [hp.2] at hx
  have hfix := (straightening_fixed_of_coordinate_gt m hm sides (escapeBeforeInverse m hm sides a (y,stagingTime m hm sides)) 0
    (by rw [hx]; exact ((stagingTime_bounds m hm sides).2.1).trans_le (le_abs_self _))).2
  rw [escape,hfix]
  ext i
  fin_cases i
  · change escapeBeforeInverse m hm sides a (y,stagingTime m hm sides) 0 = _
    exact hx
  · change escapeBeforeInverse m hm sides a (y,stagingTime m hm sides) 1 =
      planarStart m hm sides a (y,-escapeDepth (escapeWidth m hm sides)) 1
    rw [escapeBeforeInverse_one,hp.1]
  · change escapeBeforeInverse m hm sides a (y,stagingTime m hm sides) 2 =
      planarStart m hm sides a (y,-escapeDepth (escapeWidth m hm sides)) 2
    rw [escapeBeforeInverse_two,hp.1]

theorem escape_staging_fixed (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (y : ℝ) (hy : |y|≤portRadius m hm a) :
    straightening m hm sides (escape m hm sides a (y,stagingTime m hm sides))=escape m hm sides a (y,stagingTime m hm sides) ∧
    (straightening m hm sides).symm (escape m hm sides a (y,stagingTime m hm sides))=escape m hm sides a (y,stagingTime m hm sides) := by
  apply straightening_fixed_of_coordinate_gt m hm sides _ 0
  rw [escape_staging_formula m hm sides a y hy]
  exact ((stagingTime_bounds m hm sides).2.1).trans_le (le_abs_self _)

theorem escape_staging_ne_highBand (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (y : ℝ) (hy : |y|≤portRadius m hm a) (b : Fin 2) (x : E2) (hx : x∈boxBandSource m) :
    escape m hm sides a (y,stagingTime m hm sides)≠constantRibbon m hm b (highHeight m hm sides) x := by
  intro he
  have h := congrFun he 0
  rw [escape_staging_formula m hm sides a y hy] at h
  have hB := constantRibbon_clock_bounds m hm b (highHeight m hm sides) x hx
  change stagingTime m hm sides-escapeDepth (escapeWidth m hm sides)=constantRibbon m hm b (highHeight m hm sides) x 0 at h
  linarith [(stagingTime_bounds m hm sides).2.2]


/-- Actual two-dimensional derivative image, proved from literal rank regularity. -/
theorem escape_rank_two (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4)
    (q : Plane) (hq : q∈escapeDomain m hm sides a) :
    Module.finrank ℝ (fderiv ℝ (escape m hm sides a) q).range=2 := by
  rw [LinearMap.finrank_range_of_inj (escape_fderiv_injective m hm sides a q hq)]
  simp [Plane,Module.finrank_prod]

theorem constantRibbon_clock_mem (m : ℕ) (hm : 0<m) (b : Fin 2) (H : ℝ)
    (x : E2) (hx : x∈boxBandSource m) :
    constantRibbon m hm b H x 0∈Icc (if b=0 then 0 else DoubleTwistLayout.width m+4)
      (if b=0 then DoubleTwistLayout.width m else 2*DoubleTwistLayout.width m+4) := by
  change physicalTranslation m b 0+x 0∈_
  fin_cases b
  · change 0≤1+x 0 ∧ 1+x 0≤DoubleTwistLayout.width m
    constructor <;> linarith [hx.1.1,hx.1.2]
  · change DoubleTwistLayout.width m+4≤DoubleTwistLayout.width m+5+x 0 ∧
      DoubleTwistLayout.width m+5+x 0≤2*DoubleTwistLayout.width m+4
    constructor <;> linarith [hx.1.1,hx.1.2]

/-- Both physical boxes remain separated over their whole closed source rectangles. -/
theorem constantRibbon_images_pairwise_disjoint (m : ℕ) (hm : 0<m) (H : ℝ) :
    Pairwise (fun b c : Fin 2 => Disjoint (constantRibbon m hm b H '' boxBandSource m)
      (constantRibbon m hm c H '' boxBandSource m)) := by
  intro b c hbc
  apply Set.disjoint_left.mpr
  rintro p ⟨x,hx,rfl⟩ ⟨z,hz,he⟩
  have hb := constantRibbon_clock_mem m hm b H x hx
  have hc := constantRibbon_clock_mem m hm c H z hz
  have h := congrFun he 0
  fin_cases b <;> fin_cases c
  · exact hbc rfl
  · change 0≤constantRibbon m hm 0 H x 0 ∧ constantRibbon m hm 0 H x 0≤DoubleTwistLayout.width m at hb
    change DoubleTwistLayout.width m+4≤constantRibbon m hm 1 H z 0 ∧
      constantRibbon m hm 1 H z 0≤2*DoubleTwistLayout.width m+4 at hc
    change constantRibbon m hm 1 H z 0=constantRibbon m hm 0 H x 0 at h
    linarith [hb.2,hc.1]
  · change DoubleTwistLayout.width m+4≤constantRibbon m hm 1 H x 0 ∧
      constantRibbon m hm 1 H x 0≤2*DoubleTwistLayout.width m+4 at hb
    change 0≤constantRibbon m hm 0 H z 0 ∧ constantRibbon m hm 0 H z 0≤DoubleTwistLayout.width m at hc
    change constantRibbon m hm 0 H z 0=constantRibbon m hm 1 H x 0 at h
    linarith [hb.1,hc.2]
  · exact hbc rfl

theorem highLens_disjoint_otherBand (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2)
    (c : LensIndex m) (b : Fin 2) (hb : c.1≠b) :
    Disjoint (range (lensSpaceDisk m hm c (highHeight m hm sides)))
      (constantRibbon m hm b (highHeight m hm sides) '' boxBandSource m) :=
  (constantRibbon_images_pairwise_disjoint m hm (highHeight m hm sides) hb).mono_left
    (lensSpaceDisk_image_subset_boxBand m hm c _)


end KnotHolonomy.Family.DoubleTwistSeifertDiskComplementCoordinates
