import GG39bProductFiniteEstimates
import GG39bCorePhase
import GG39bGuardEstimates

/-! The exact core/tail phase and its larger guard are multiplied by the
actual finite native boundary partition. Uniform fixed-chart estimates include
both their compact transition region and every unchanged integer translate. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1800000
open Set Function Topology Filter
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bStepProduct
open GG39bSquareCover

def phase (g : Bool) : ℝ→ℝ := if g then GG39bPhase.tailGuard else GG39bPhase.tail
def timeGenerator (g : Bool) : ℝ→ℝ := if g then GG39bFixedGrid.guard else GG39bFixedGrid.bump

theorem phase_smooth (g : Bool) : ContDiff ℝ ∞ (phase g) := by
  cases g
  · exact GG39bPhase.tail_smooth
  · exact GG39bPhase.tailGuard_smooth
theorem phase_zero (g : Bool) : phase g 1=0 := by
  cases g
  · exact GG39bPhase.tail_zero (by norm_num)
  · exact GG39bPhase.tailGuard_zero (by norm_num)
theorem phase_one (g : Bool) : phase g 0=1 := by
  cases g
  · exact GG39bPhase.tail_one (by norm_num)
  · exact Real.smoothTransition.one_of_one_le (by norm_num)
theorem timeGenerator_smooth (g : Bool) : ContDiff ℝ ∞ (timeGenerator g) := by
  cases g
  · exact GG39bFixedGrid.bump_smooth
  · exact GG39bFixedGrid.guard_smooth
theorem timeGenerator_support (g : Bool) : tsupport (timeGenerator g)⊆Icc (-2:ℝ) 4 := by
  cases g
  · exact GG39bFixedGrid.bump_tsupport.trans (Icc_subset_Icc (by norm_num) (by norm_num))
  · exact GG39bFixedGrid.guard_tsupport

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  (I : ModelWithCorners ℝ E H) {ι κ : Type*} [Fintype ι] [Fintype κ]
  (e : ι→OpenPartialHomeomorph M F)
  (p : Data I M ι univ (fun i=>(e i).source))
  {U : κ→Set M} (r : Data I M κ univ U) (c : M×ℝ→ℝ)

def boundary (g : Bool) (i : κ) : M→ℝ := if g then r.guard i else r.scalar i
def prefactor (g : Bool) (i : κ) (q : M×ℝ) : ℝ := phase g (c q)*boundary I r g i q.1
def scalar (g : Bool) (i : κ) (k : ℤ) (q : M×ℝ) : ℝ := prefactor I r c g i q*timeGenerator g (q.2-k)

theorem boundary_smooth (g : Bool) (i : κ) : ContMDiff I 𝓘(ℝ) ∞ (boundary I r g i) := by
  cases g
  · exact r.smooth i
  · exact r.guard_smooth i

variable (hc : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ c)
  (he : ∀i,ContMDiffOn 𝓘(ℝ,F) I ∞ (e i).symm (e i).target)
  (a b : ℝ) (hlo : ∀q,q.2≤a→c q=1) (hhi : ∀q,b≤q.2→c q=0)

include hc in
theorem prefactor_smooth (g : Bool) (i : κ) : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (prefactor I r c g i) :=
  ((phase_smooth g).contMDiff.comp hc).mul ((boundary_smooth I r g i).comp contMDiff_fst)

include hc in
theorem scalar_smooth (g : Bool) (i : κ) (k : ℤ) : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (scalar I r c g i k) :=
  (prefactor_smooth I r c hc g i).mul ((timeGenerator_smooth g).contMDiff.comp (contMDiff_snd.sub contMDiff_const))

include hlo in
theorem prefactor_low (g : Bool) (i : κ) (q : M×ℝ) (hq : q.2≤a) : prefactor I r c g i q=0 := by
  simp only [prefactor,hlo q hq,phase_zero,zero_mul]
include hhi in
theorem prefactor_high (g : Bool) (i : κ) (q : M×ℝ) (hq : b≤q.2) : prefactor I r c g i q=boundary I r g i q.1 := by
  simp only [prefactor,hhi q hq,phase_one,one_mul]

def derivativeBound (g : Bool) (m : ℕ) : ℝ :=
  GG39bProductFiniteEstimates.derivativeBound I e p (prefactor I r c g) (timeGenerator g) m

theorem derivativeBound_positive (g : Bool) (m : ℕ) : 0<derivativeBound I e p r c g m :=
  GG39bProductFiniteEstimates.derivativeBound_positive I e p _ _ m

include hc he hlo hhi in
theorem native_bound (g : Bool) (m j : ℕ) (hj : j≤m) (i : ι) (v : κ) (k : ℤ) (q : F×ℝ)
    (hq : q.1∈(e i).target) (hy : (e i).symm q.1∈tsupport (p.scalar i)) :
    ‖iteratedFDeriv ℝ j (fun z=>scalar I r c g v k ((e i).symm z.1,z.2)) q‖≤derivativeBound I e p r c g m :=
  GG39bProductFiniteEstimates.native_bound I e p _ (boundary I r g)
    (prefactor_smooth I r c hc g) (boundary_smooth I r g) he (timeGenerator g)
    (timeGenerator_smooth g) a b (-2) 4 (timeGenerator_support g)
    (prefactor_low I r c a hlo g) (prefactor_high I r c b hhi g) m j hj i v k q hq hy

#print axioms native_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bStepProduct
