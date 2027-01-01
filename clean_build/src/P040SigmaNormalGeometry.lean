import P040SigmaLocalCubeCap

/-! Actual bounded rank-two normal fibres, distinct from the AD08 rank-four class. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
open Set Function Filter CategoryTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open DG01 DG01.RationalCap DG07

def clamped2 : C(PD04.V 2,PD04.V 2) :=
  ⟨fun y => WithLp.toLp 2 (fun i => PD06.unitClamp (y i)),by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    unfold PD06.unitClamp
    fun_prop⟩

theorem originalPlaneClamp_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ v : PD04.V 2, ‖clamped2 v‖ ≤ B := by
  let K : Set (PD04.V 2) := (WithLp.toLp 2) '' (Icc (-1 : Fin 2 → ℝ) 1)
  have hK : IsCompact K :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
  obtain ⟨B,hB,bound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨B,hB,fun v => bound _ ?_⟩
  refine ⟨fun i => PD06.unitClamp (v i),?_,rfl⟩
  exact ⟨fun i => (PD06.unitClamp_bounds (v i)).1,
    fun i => (PD06.unitClamp_bounds (v i)).2⟩

theorem clamped2_eq_zero_iff (v : PD04.V 2) : clamped2 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply WithLp.ofLp_injective 2
    funext j
    exact (unitClamp_eq_zero_iff (v.ofLp j)).mp
      (congrArg (fun w : PD04.V 2 => w.ofLp j) h)
  · intro h
    subst v
    apply WithLp.ofLp_injective 2
    funext j
    exact (unitClamp_eq_zero_iff 0).mpr rfl

variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (PD04.V 2))

def normalCoordinate (p : Y) (r : ℝ) (v : PD04.V 2) : PD04.V 2 :=
  e p p + r • clamped2 v

theorem normalCoordinate_continuous (p : Y) (r : ℝ) :
    Continuous (normalCoordinate Y e p r) :=
  continuous_const.add (clamped2.continuous.const_smul r)

def normalPoint (p : Y) (r : ℝ) (v : PD04.V 2) :
    Y :=
  (e p).symm (normalCoordinate Y e p r v)
/-- All normal fibres use the fixed original positive chart and a positive
radius.  Containment is the bounded geometric part of the DG02/DG03 input. -/
structure NormalFiberGeometry
    (T : Set (Y × Y)) where
  radius : Y → ℝ
  radius_pos : ∀ p, 0 < radius p
  coordinate_inside : ∀ p v,
    normalCoordinate Y e p (radius p) v ∈
      (e p).target
  tube_inside : ∀ p v, (p, normalPoint Y e p (radius p) v) ∈ T

variable {T : Set (Y × Y)}

def normalFiber (G : NormalFiberGeometry Y e T)
    (p : Y) : C(PD04.V 2,T) where
  toFun v := ⟨(p, normalPoint Y e p (G.radius p) v), G.tube_inside p v⟩
  continuous_toFun := (continuous_const.prodMk
    ((e p).symm.continuousOn.comp_continuous
      (normalCoordinate_continuous Y e p (G.radius p))
      (G.coordinate_inside p))).subtype_mk _

theorem normalFiber_first (G : NormalFiberGeometry Y e T)
    (p : Y) (v : PD04.V 2) :
    (normalFiber Y e G p v).val.1 = p := rfl

theorem normalFiber_coordinate (G : NormalFiberGeometry Y e T)
    (p : Y) (v : PD04.V 2) :
    e p ((normalFiber Y e G p v).val.2) =
      e p p + G.radius p • clamped2 v :=
  (e p).right_inv (G.coordinate_inside p v)

theorem normalFiber_zero (ec : ∀ p, p ∈ (e p).source) (G : NormalFiberGeometry Y e T)
    (p : Y) :
    (normalFiber Y e G p 0).val = (p,p) := by
  apply Prod.ext
  · rfl
  · change (e p).symm
      (e p p + G.radius p • clamped2 0) = p
    rw [(clamped2_eq_zero_iff 0).mpr rfl, smul_zero, add_zero]
    exact (e p).left_inv (ec p)

theorem normalFiber_off_zero (G : NormalFiberGeometry Y e T)
    (p : Y) :
    MapsTo (normalFiber Y e G p) ({0}ᶜ : Set (PD04.V 2))
      (fun q : T => q.val.1 ≠ q.val.2) := by
  intro v hv he
  change v ≠ 0 at hv
  have hc := normalFiber_coordinate Y e G p v
  change p = normalPoint Y e p (G.radius p) v at he
  change e p (normalPoint Y e p (G.radius p) v) =
    e p p + G.radius p • clamped2 v at hc
  rw [← he] at hc
  have hs : G.radius p • clamped2 v = 0 := by
    exact add_left_cancel (hc.symm.trans (add_zero _).symm)
  have hz : clamped2 v = 0 :=
    (smul_eq_zero.mp hs).resolve_left (ne_of_gt (G.radius_pos p))
  exact hv ((clamped2_eq_zero_iff v).mp hz)

def normalFiberPair (G : NormalFiberGeometry Y e T)
    (p : Y) :
    planeModelPair ⟶ normalTubePair Y T :=
  subsetMap (normalFiber Y e G p) (normalFiber_off_zero Y e G p)

#print axioms normalFiber_off_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
