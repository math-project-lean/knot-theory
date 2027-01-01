import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualSignedSeamShell
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01
def normalAxis : C(ℝ,V 4) := ⟨fun s => WithLp.toLp 2 ![0,0,0,s],by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi;intro i;fin_cases i <;> fun_prop⟩
theorem normalAxis_zeroTan (s : ℝ) : tangentialProjection (normalAxis s) = 0 := by ext i;fin_cases i <;> rfl
theorem find_true_interior_witness {X : Type} [TopologicalSpace X] (B : Set X) (G : C(V 4,X)) (p : B)
    (bottom : G (normalAxis (-1)) = p.val) {ε : ℝ} (he : 0<ε)
    (collar : ∀ y,G y ∈ B ↔ inwardTime ε y = 0)
    (C : Set (GC01.Double B)) (inside : p.val ∈ interior ((inclusion B true) ⁻¹' C)) :
    ∃ s : ℝ, s ∈ Ioo (-1:ℝ) 1 ∧ (∀ i, |normalAxis s i| < 1) ∧
       inclusion B true (G (normalAxis s)) ∈ C ∧ G (normalAxis s) ∉ B ∧
       inclusion B true (G (normalAxis s)) ∉ range (inclusion B false) := by
  let O := (G.comp normalAxis) ⁻¹' interior ((inclusion B true) ⁻¹' C)
  have op : IsOpen O := isOpen_interior.preimage (G.comp normalAxis).continuous
  have pt : -1 ∈ O := by change G (normalAxis (-1)) ∈ interior ((inclusion B true) ⁻¹' C);rw [bottom];exact inside
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op (-1) pt
  let t := min 1 (r/2)
  have tpos : 0<t := lt_min (by norm_num) (by linarith)
  have t1 : t ≤ 1 := min_le_left _ _
  have tr : t < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let s := -1+t
  have hs : s ∈ Ioo (-1:ℝ) 1 := ⟨by dsimp only [s];linarith,by dsimp only [s];linarith⟩
  have mem : s ∈ O := by
    apply sub;rw [Metric.mem_ball,Real.dist_eq,show s-(-1) = t by dsimp only [s];ring,abs_of_pos tpos];exact tr
  have ip : G (normalAxis s) ∈ interior ((inclusion B true) ⁻¹' C) := mem
  have b : G (normalAxis s) ∉ B := by
    intro h;have z := (collar _).mp h
    change ε/4*(unitClamp s +1) = 0 at z
    rw [unitClamp_eq _ ⟨hs.1.le,hs.2.le⟩] at z
    exact (mul_pos (div_pos he (by norm_num)) (by linarith [hs.1])).ne' z
  have ip' : G (normalAxis s) ∈ ((inclusion B true) ⁻¹' C) := interior_subset ip
  refine ⟨s,hs,?_,ip',b,?_⟩
  · intro i;fin_cases i
    · norm_num [normalAxis]
    · norm_num [normalAxis]
    · norm_num [normalAxis]
    · exact abs_lt.mpr hs
  · rintro ⟨a,h⟩
    exact b ((seam_eq_iff B _ _).mp h.symm).2
#print axioms find_true_interior_witness
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
