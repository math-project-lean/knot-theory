import CT01OriginalRetainedSignedSuppliers
import CT01ActualBouquetIntegralProjector
import CT01ActualBouquetSignedCutLift
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Topology Function
namespace CT01NativeCirclePhaseSectors
def phase (P : ℝ) : C(ℝ,Circle) :=
  ⟨fun t => Circle.exp (2*Real.pi/P*t),Circle.exp.continuous.comp (continuous_const.mul continuous_id)⟩
theorem phase_period (P : ℝ) (hP : 0<P) (t : ℝ) : phase P (t+P) = phase P t := by
  change Circle.exp (2*Real.pi/P*(t+P)) = Circle.exp (2*Real.pi/P*t)
  rw [mul_add,div_mul_cancel₀ _ hP.ne',Circle.exp_add_two_pi]
#print axioms phase_period

theorem phase_isOpenMap (P : ℝ) (hP : 0<P) : IsOpenMap (phase P) := by
  let k := 2*Real.pi/P
  have hk : 0<k := div_pos (mul_pos (by norm_num) Real.pi_pos) hP
  exact Circle.isCoveringMap_exp.isOpenMap.comp (Homeomorph.mulLeft₀ k hk.ne').isOpenMap

theorem phase_inj_period (P : ℝ) (hP : 0<P) (a : ℝ) : Set.InjOn (phase P) (Ico a (a+P)) := by
  let k := 2*Real.pi/P
  have hk : 0<k := div_pos (mul_pos (by norm_num) Real.pi_pos) hP
  have hp : k*P=2*Real.pi := div_mul_cancel₀ _ hP.ne'
  have mem {t : ℝ} (ht : t∈Ico a (a+P)) : k*t∈Ico (k*a) (k*a+2*Real.pi) := by
    refine ⟨mul_le_mul_of_nonneg_left ht.1 hk.le,?_⟩
    have x := mul_lt_mul_of_pos_left ht.2 hk
    rwa [mul_add,hp] at x
  intro x hx y hy h
  have H : k*x=k*y := Circle.exp_injOn_Ico (by linarith : (k*a+2*Real.pi)-(k*a) ≤ 2*Real.pi)
    (mem hx) (mem hy) h
  exact (mul_right_inj' hk.ne').mp H

theorem phase_surj_period (P : ℝ) (hP : 0<P) (a : ℝ) (z : Circle) :
    ∃ r∈Ico a (a+P), phase P r=z := by
  obtain ⟨θ,hθ⟩ := Circle.exp_surjective z
  let k := 2*Real.pi/P
  have hk : 0<k := div_pos (mul_pos (by norm_num) Real.pi_pos) hP
  obtain ⟨n,hn⟩ := (existsUnique_add_zsmul_mem_Ico hP (θ/k) a).exists
  have per : Periodic (phase P) P := phase_period P hP
  refine ⟨θ/k + n • P, hn,(per.zsmul n (θ/k)).trans ?_⟩
  change Circle.exp (k*(θ/k)) = z
  have ht : k*(θ/k)=θ := by field_simp
  rw [ht,hθ]

/-- The open sector /on the original circle/, not a substitute interval type. -/
def sector (P a b : ℝ) : Set Circle := phase P '' Ioo a b

theorem sector_isOpen (P a b : ℝ) (hP : 0<P) : IsOpen (sector P a b) :=
  phase_isOpenMap P hP _ isOpen_Ioo

theorem phase_mem_first {P a b r : ℝ} (hP : 0<P) (_ab : a<b) (ba : b<a+P)
    (hr : r∈Ico a (a+P)) :
    phase P r∈sector P a b ↔ a<r ∧ r<b := by
  constructor
  · rintro ⟨t,ht,h⟩
    have E := phase_inj_period P hP a (show t∈Ico a (a+P) from ⟨ht.1.le,ht.2.trans ba⟩) hr h
    exact E ▸ ht
  · exact fun h => ⟨r,h,rfl⟩

theorem phase_mem_second {P a b r : ℝ} (hP : 0<P) (ab : a<b) (_ba : b<a+P)
    (hr : r∈Ico a (a+P)) :
    phase P r∈sector P b (a+P) ↔ b<r ∧ r<a+P := by
  constructor
  · rintro ⟨t,ht,h⟩
    have E := phase_inj_period P hP a (show t∈Ico a (a+P) from ⟨(ab.trans ht.1).le,ht.2⟩) hr h
    exact E ▸ ht
  · exact fun h => ⟨r,h,rfl⟩

theorem sectors_disjoint {P a b : ℝ} (hP : 0<P) (ab : a<b) (ba : b<a+P) :
    Disjoint (sector P a b) (sector P b (a+P)) := by
  apply Set.disjoint_left.mpr
  intro z hz h'z
  obtain ⟨r,hr,rfl⟩ := phase_surj_period P hP a z
  exact (not_lt_of_ge ((phase_mem_first hP ab ba hr).mp hz).2.le) ((phase_mem_second hP ab ba hr).mp h'z).1

theorem sectors_cover {P a b : ℝ} (hP : 0<P) (ab : a<b) (ba : b<a+P) (z : Circle) :
    (z≠phase P a ∧ z≠phase P b) ↔ z∈sector P a b ∨ z∈sector P b (a+P) := by
  obtain ⟨r,hr,rfl⟩ := phase_surj_period P hP a z
  have ha : a∈Ico a (a+P) := ⟨le_rfl,by linarith⟩
  have hb : b∈Ico a (a+P) := ⟨ab.le,ba⟩
  have eqA : phase P r=phase P a ↔ r=a := ⟨fun h => phase_inj_period P hP a hr ha h,congrArg _⟩
  have eqB : phase P r=phase P b ↔ r=b := ⟨fun h => phase_inj_period P hP a hr hb h,congrArg _⟩
  rw [ne_eq,ne_eq,eqA,eqB,phase_mem_first hP ab ba hr,phase_mem_second hP ab ba hr]
  rcases hr with ⟨har,hrp⟩
  constructor
  · rintro ⟨hna,hnb⟩
    rcases lt_or_gt_of_ne hnb with h | h
    · exact Or.inl ⟨lt_of_le_of_ne har (Ne.symm hna),h⟩
    · exact Or.inr ⟨h,hrp⟩
  · rintro (⟨h,k⟩ | ⟨h,_⟩)
    · exact ⟨ne_of_gt h,ne_of_lt k⟩
    · exact ⟨ne_of_gt (ab.trans h),ne_of_gt h⟩

/-- Exact inequalities near the positive crossing, including negative clock lifts t<a. -/
theorem first_sector_germs {P a b t : ℝ} (hP : 0<P) (ab : a<b) (ba : b<a+P)
    (ltP : b-P<t) (ltB : t<b) :
    (phase P t∈sector P a b ↔ a<t) ∧ (phase P t∈sector P b (a+P) ↔ t<a) := by
  by_cases h : a≤t
  · have hr : t∈Ico a (a+P) := ⟨h,ltB.trans ba⟩
    rw [phase_mem_first hP ab ba hr,phase_mem_second hP ab ba hr]
    constructor
    · exact ⟨And.left,fun k => ⟨k,ltB⟩⟩
    · exact ⟨fun k => False.elim (lt_asymm ltB k.1),fun k => False.elim ((not_lt_of_ge h) k)⟩
  · have ha := lt_of_not_ge h
    have high : b<t+P := by linarith
    have hr : t+P∈Ico a (a+P) := ⟨(ab.trans high).le,by linarith⟩
    rw [←phase_period P hP t,phase_mem_first hP ab ba hr,phase_mem_second hP ab ba hr]
    constructor
    · exact ⟨fun k => False.elim (lt_asymm high k.2),fun k => False.elim (lt_asymm ha k)⟩
    · exact ⟨fun _ => ha,fun _ => ⟨high,hr.2⟩⟩

theorem second_sector_germs {P a b t : ℝ} (hP : 0<P) (ab : a<b) (ba : b<a+P)
    (ltA : a<t) (ltP : t<a+P) :
    (phase P t∈sector P a b ↔ t<b) ∧ (phase P t∈sector P b (a+P) ↔ b<t) := by
  have hr : t∈Ico a (a+P) := ⟨ltA.le,ltP⟩
  rw [phase_mem_first hP ab ba hr,phase_mem_second hP ab ba hr]
  exact ⟨⟨And.right,fun h => ⟨ltA,h⟩⟩,⟨And.left,fun h => ⟨h,ltP⟩⟩⟩
#print axioms sector_isOpen
#print axioms sectors_disjoint
#print axioms sectors_cover
#print axioms first_sector_germs
#print axioms second_sector_germs

open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Topology.FiniteMultigraphRealization
open CT01ActualBouquetSignedCutLift

/-- Native signed data now need only TWO concrete local charts with raw real
phase inequalities. The circle sectors and their coverage are constructed here. -/
def signedArcsOfTwoPhases (P a b : ℝ) (hP : 0<P) (ab : a<b) (ba : b<a+P)
    (f : C(Circle,Graph)) (e : Fin 2) (u : unitInterval)
    (fiber : ∀ z, f z=edgeMap source target e u ↔ z=phase P a ∨ z=phase P b)
    (firstGerm : ∃ (W : Set Circle) (s : Circle→unitInterval), IsOpen W ∧ phase P a∈W ∧ ContinuousOn s W ∧
      (∀ z∈W, f z=edgeMap source target e (s z)) ∧
      (∀ z∈W, ∃ t, z=phase P t ∧ b-P<t ∧ t<b ∧
        (a<t ↔ (u:ℝ)<s z) ∧ (t<a ↔ (s z:ℝ)<u)))
    (secondGerm : ∃ (W : Set Circle) (s : Circle→unitInterval), IsOpen W ∧ phase P b∈W ∧ ContinuousOn s W ∧
      (∀ z∈W, f z=edgeMap source target e (s z)) ∧
      (∀ z∈W, ∃ t, z=phase P t ∧ a<t ∧ t<a+P ∧
        (t<b ↔ (u:ℝ)<s z) ∧ (b<t ↔ (s z:ℝ)<u))) :
    SignedArcs f e u where
  high := sector P a b
  low := sector P b (a+P)
  highOpen := sector_isOpen P a b hP
  lowOpen := sector_isOpen P b (a+P) hP
  disj := sectors_disjoint hP ab ba
  off z := by rw [←sectors_cover hP ab ba z, ne_eq, fiber,not_or]
  localClock z hz := by
    rcases (fiber z).mp hz with he | he
    · subst z
      obtain ⟨W,s,op,hw,cs,ff,k⟩ := firstGerm
      refine ⟨W,s,op,hw,cs,ff,?_,?_⟩
      · intro z hz
        obtain ⟨t,rfl,l,r,j,_⟩ := k z hz
        exact (first_sector_germs hP ab ba l r).1.trans j
      · intro z hz
        obtain ⟨t,rfl,l,r,_,j⟩ := k z hz
        exact (first_sector_germs hP ab ba l r).2.trans j
    · subst z
      obtain ⟨W,s,op,hw,cs,ff,k⟩ := secondGerm
      refine ⟨W,s,op,hw,cs,ff,?_,?_⟩
      · intro z hz
        obtain ⟨t,rfl,l,r,j,_⟩ := k z hz
        exact (second_sector_germs hP ab ba l r).1.trans j
      · intro z hz
        obtain ⟨t,rfl,l,r,_,j⟩ := k z hz
        exact (second_sector_germs hP ab ba l r).2.trans j
#print axioms signedArcsOfTwoPhases


/-- No global cyclic ordering of raw band labels has to be assumed. -/
theorem second_representative (P : ℝ) (hP : 0<P) (a : ℝ) (z : Circle) (hz : z≠phase P a) :
    ∃ b, a<b ∧ b<a+P ∧ phase P b=z := by
  obtain ⟨b,hb,eq⟩ := phase_surj_period P hP a z
  refine ⟨b,lt_of_le_of_ne hb.1 ?_,hb.2,eq⟩
  intro h
  exact hz (eq.symm.trans (congrArg (phase P) h.symm))

theorem phase_eq_period_shift (P : ℝ) (hP : 0<P) (s t : ℝ) :
    phase P s=phase P t ↔ ∃ n : ℤ, s=t+(n:ℝ)*P := by
  let k := 2*Real.pi/P
  have hk : 0<k := div_pos (mul_pos (by norm_num) Real.pi_pos) hP
  have hp : k*P=2*Real.pi := div_mul_cancel₀ _ hP.ne'
  constructor
  · intro he
    change Circle.exp (k*s)=Circle.exp (k*t) at he
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp he
    refine ⟨n,(mul_right_inj' hk.ne').mp ?_⟩
    rw [hn,mul_add,←hp]
    ring
  · rintro ⟨n,rfl⟩
    have per : Periodic (phase P) P := phase_period P hP
    simpa only [zsmul_eq_mul] using per.zsmul n t
#print axioms second_representative
#print axioms phase_eq_period_shift
end CT01NativeCirclePhaseSectors
