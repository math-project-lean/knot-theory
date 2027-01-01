import OriginalOutgoingRealBallQuotient
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {X Y : Type*}
theorem finite722_ball_preimage (A : MetricSpace X) (M : MetricSpace Y)
    (n : ℕ) (hn : 0<n) (D : X→X) (π : X→Y)
    (pull : ∀ a b,M.toEMetricSpace.edist (π a) (π b)=finiteDeckDistance n D A.toEMetricSpace.edist a b)
    (a : X) (r : ℝ≥0∞) :
    π ⁻¹' {y | M.toEMetricSpace.edist (π a) y<r} =
      ⋃ j : Fin n,{b | A.toEMetricSpace.edist (D^[j.val] a) b<r} ∧
    π ⁻¹' {y | M.toEMetricSpace.edist (π a) y≤r} =
      ⋃ j : Fin n,{b | A.toEMetricSpace.edist (D^[j.val] a) b≤r} := by
  letI := A
  letI := M
  have value (b : X) : M.toEMetricSpace.edist (π a) (π b)=finiteDeckDistance n D A.toEMetricSpace.edist b a := by
    rw [edist_comm (π a) (π b),pull]
  constructor
  · ext b
    simp only [mem_preimage,mem_ofPred_eq,mem_iUnion,value]
    constructor
    · intro h
      obtain ⟨j,hj⟩ := finiteDeckDistance_attained n hn D A.toEMetricSpace.edist b a
      exact ⟨j,by rw [edist_comm]; rwa [←hj]⟩
    · rintro ⟨j,hj⟩
      have hi := iInf_le (fun k : Fin n=>A.toEMetricSpace.edist b (D^[k.val] a)) j
      exact hi.trans_lt (by rwa [edist_comm])
  · ext b
    simp only [mem_preimage,mem_ofPred_eq,mem_iUnion,value]
    constructor
    · intro h
      obtain ⟨j,hj⟩ := finiteDeckDistance_attained n hn D A.toEMetricSpace.edist b a
      exact ⟨j,by rw [edist_comm]; rwa [←hj]⟩
    · rintro ⟨j,hj⟩
      have hi := iInf_le (fun k : Fin n=>A.toEMetricSpace.edist b (D^[k.val] a)) j
      exact hi.trans (by rwa [edist_comm])
#print axioms finite722_ball_preimage
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
