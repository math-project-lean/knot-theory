import TwoPointPhysicalReadback
open Set Filter Topology UniformSpace Function
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u
variable {X:Type u} [PseudoEMetricSpace X]

theorem finitePairDistanceOfNearby {a b c d:X} (ac:edist a c≠⊤) (bd:edist b d≠⊤):
    edist a b≠⊤ ↔ edist c d≠⊤ :=by
  constructor
  · intro ab
    have ca:edist c a≠⊤:=by rw [edist_comm];exact ac
    have h:=edist_triangle4 c a b d
    exact (h.trans_lt (lt_top_iff_ne_top.mpr (by simp [ca,ab,bd]))).ne
  · intro cd
    have db:edist d b≠⊤:=by rw [edist_comm];exact bd
    have h:=edist_triangle4 a c d b
    exact (h.trans_lt (lt_top_iff_ne_top.mpr (by simp [ac,cd,db]))).ne

theorem scalarOriginalDistanceBound (a b c d:X):
    edist (edist a b).toReal (edist c d).toReal≤edist a c+edist b d:=by
  by_cases hh:edist a c+edist b d=⊤
  · simp [hh]
  have ac:edist a c≠⊤:=by intro t; simp [t] at hh
  have bd:edist b d≠⊤:=by intro t; simp [t] at hh
  have ca:edist c a≠⊤:=by rw [edist_comm];exact ac
  have db:edist d b≠⊤:=by rw [edist_comm];exact bd
  have iff:=finitePairDistanceOfNearby ac bd
  by_cases ab:edist a b=⊤
  · have cd:edist c d=⊤:=by by_contra h; exact iff.mpr h ab
    simp [ab,cd]
  have cd:=iff.mp ab
  have h1:=ENNReal.toReal_mono (show edist a c+edist c d+edist d b≠⊤ by simp [ac,cd,db]) (edist_triangle4 a c d b)
  have h2:=ENNReal.toReal_mono (show edist c a+edist a b+edist b d≠⊤ by simp [ca,ab,bd]) (edist_triangle4 c a b d)
  rw [ENNReal.toReal_add (by simp [ac,cd]) db,ENNReal.toReal_add ac cd,edist_comm d b] at h1
  rw [ENNReal.toReal_add (by simp [ca,ab]) bd,ENNReal.toReal_add ca ab,edist_comm c a] at h2
  rw [edist_dist,Real.dist_eq,← ENNReal.ofReal_toReal hh,ENNReal.toReal_add ac bd]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_le]
  constructor <;> linarith

def infiniteOriginalDistanceFlag (a b:X):ℝ:=if edist a b=⊤ then 1 else 0

theorem infiniteOriginalDistanceFlagBound (a b c d:X):
  edist (infiniteOriginalDistanceFlag a b) (infiniteOriginalDistanceFlag c d)≤edist a c+edist b d:=by
  by_cases hh:edist a c+edist b d=⊤
  · simp [hh]
  have ac:edist a c≠⊤:=by intro t; simp [t] at hh
  have bd:edist b d≠⊤:=by intro t; simp [t] at hh
  have iff:=finitePairDistanceOfNearby ac bd
  by_cases ab:edist a b=⊤
  · have cd:edist c d=⊤:=by by_contra h; exact iff.mpr h ab
    simp [infiniteOriginalDistanceFlag,ab,cd]
  · simp [infiniteOriginalDistanceFlag,ab,iff.mp ab]
#print axioms scalarOriginalDistanceBound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
