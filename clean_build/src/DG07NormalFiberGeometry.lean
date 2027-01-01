import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalCapHomologyConsumer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD08
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06WallClampHomotopy

/-! Fixed chart normal fibres and their original AD08 model readback.
The proofs are over an abstract carrier; the public actual specialization
is fixed to the same retained PD11 positive point charts. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
open Set CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.ContractRevision20261109
open DG01 DG01.RationalCap

theorem unitClamp_eq_zero_iff (t : ℝ) : PD06.unitClamp t = 0 ↔ t = 0 := by
  constructor
  · intro h
    by_contra ht
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hm : min (1 : ℝ) t = t := min_eq_right (by linarith)
      have hn : max (-1 : ℝ) (min 1 t) < 0 := by
        rw [hm]
        exact max_lt (by norm_num) hneg
      change max (-1 : ℝ) (min 1 t) = 0 at h
      linarith
    · have hm : 0 < min (1 : ℝ) t := lt_min (by norm_num) hpos
      have hp : 0 < max (-1 : ℝ) (min 1 t) :=
        lt_of_lt_of_le hm (le_max_right _ _)
      change max (-1 : ℝ) (min 1 t) = 0 at h
      linarith
  · intro h
    subst t
    norm_num [PD06.unitClamp]

theorem clamped4_eq_zero_iff (v : PD04.V 4) : PD06.clamped4 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply WithLp.ofLp_injective 2
    funext j
    exact (unitClamp_eq_zero_iff (v.ofLp j)).mp
      (congrArg (fun w : PD04.V 4 => w.ofLp j) h)
  · intro h
    subst v
    apply WithLp.ofLp_injective 2
    funext j
    exact (unitClamp_eq_zero_iff 0).mpr rfl

variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (PD04.V 4))

def normalCoordinate (p : Y) (r : ℝ) (v : PD04.V 4) : PD04.V 4 :=
  e p p + r • PD06.clamped4 v

theorem normalCoordinate_continuous (p : Y) (r : ℝ) :
    Continuous (normalCoordinate Y e p r) :=
  continuous_const.add (PD06.clamped4.continuous.const_smul r)

def normalPoint (p : Y) (r : ℝ) (v : PD04.V 4) :
    Y :=
  (e p).symm (normalCoordinate Y e p r v)

def normalTubePair
    (T : Set (Y × Y)) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of T) (fun p : T => p.val.1 ≠ p.val.2)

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
    (p : Y) : C(PD04.V 4,T) where
  toFun v := ⟨(p, normalPoint Y e p (G.radius p) v), G.tube_inside p v⟩
  continuous_toFun := (continuous_const.prodMk
    ((e p).symm.continuousOn.comp_continuous
      (normalCoordinate_continuous Y e p (G.radius p))
      (G.coordinate_inside p))).subtype_mk _

theorem normalFiber_first (G : NormalFiberGeometry Y e T)
    (p : Y) (v : PD04.V 4) :
    (normalFiber Y e G p v).val.1 = p := rfl

theorem normalFiber_coordinate (G : NormalFiberGeometry Y e T)
    (p : Y) (v : PD04.V 4) :
    e p ((normalFiber Y e G p v).val.2) =
      e p p + G.radius p • PD06.clamped4 v :=
  (e p).right_inv (G.coordinate_inside p v)

theorem normalFiber_zero (ec : ∀ p, p ∈ (e p).source) (G : NormalFiberGeometry Y e T)
    (p : Y) :
    (normalFiber Y e G p 0).val = (p,p) := by
  apply Prod.ext
  · rfl
  · change (e p).symm
      (e p p + G.radius p • PD06.clamped4 0) = p
    rw [(clamped4_eq_zero_iff 0).mpr rfl, smul_zero, add_zero]
    exact (e p).left_inv (ec p)

theorem normalFiber_off_zero (G : NormalFiberGeometry Y e T)
    (p : Y) :
    MapsTo (normalFiber Y e G p) ({0}ᶜ : Set (PD04.V 4))
      (fun q : T => q.val.1 ≠ q.val.2) := by
  intro v hv he
  change v ≠ 0 at hv
  have hc := normalFiber_coordinate Y e G p v
  change p = normalPoint Y e p (G.radius p) v at he
  change e p (normalPoint Y e p (G.radius p) v) =
    e p p + G.radius p • PD06.clamped4 v at hc
  rw [← he] at hc
  have hs : G.radius p • PD06.clamped4 v = 0 := by
    exact add_left_cancel (hc.symm.trans (add_zero _).symm)
  have hz : PD06.clamped4 v = 0 :=
    (smul_eq_zero.mp hs).resolve_left (ne_of_gt (G.radius_pos p))
  exact hv ((clamped4_eq_zero_iff v).mp hz)

def normalFiberPair (G : NormalFiberGeometry Y e T)
    (p : Y) :
    SourceCapSmallConePair.ambientFourPuncturedPair ⟶ normalTubePair Y T :=
  subsetMap (normalFiber Y e G p) (normalFiber_off_zero Y e G p)

def normalThomPullback (G : NormalFiberGeometry Y e T)
    (tau : (dualQ (normalTubePair Y T)).X 4)
    (p : Y) : AD08.C.X 4 ⟶ AD08.R :=
  (pairChainMap (normalFiberPair Y e G p)).f 4 ≫ tau

/-- The exact separately allocated DG03/DG04 output: the normal pullback
of the same Thom cochain differs from the original AD08 model by the actual
degree-three coboundary. It cannot be replaced by a rescaled model. -/
structure ModelThomNormalization
    (tau : (dualQ (normalTubePair Y T)).X 4) where
  geometry : NormalFiberGeometry Y e T
  correction : Y → (AD08.C.X 3 ⟶ AD08.R)
  original_readback : ∀ p, normalThomPullback Y e geometry tau p =
    AD08.normalizedCochain AD08.retainedCocycle + AD08.C.d 4 3 ≫ correction p

theorem modelThom_positive_cube
    (tau : (dualQ (normalTubePair Y T)).X 4)
    (D3 : ModelThomNormalization Y e tau) (p : Y) :
    (normalThomPullback Y e D3.geometry tau p).hom AD08.OriginalCube.chain =
      ULift.up (1 : ℚ) := by
  have h := congrArg (fun a : AD08.C.X 4 ⟶ AD08.R => a.hom AD08.OriginalCube.chain)
    (D3.original_readback p)
  change (normalThomPullback Y e D3.geometry tau p).hom AD08.OriginalCube.chain =
    (AD08.normalizedCochain AD08.retainedCocycle).hom AD08.OriginalCube.chain +
      (D3.correction p).hom ((AD08.C.d 4 3).hom AD08.OriginalCube.chain) at h
  rw [AD08.OriginalCube.boundary, map_zero, add_zero, AD08.actual_cube_value] at h
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
