import GG39bProductCoordinateExtension

/-! One finite-order constant for the real core/transition/product family in
the fixed finite native boundary charts. The finite transition translates and
all pure translates are bounded together. Guard neighborhoods identify these
Euclidean extensions with the actual native coordinate functions. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1800000
open Set Function Topology Filter
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bProductFiniteEstimates
open GG39bSquareCover
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  (I : ModelWithCorners ℝ E H) {ι κ : Type*} [Fintype ι] [Fintype κ]
  (e : ι→OpenPartialHomeomorph M F)
  (p : Data I M ι univ (fun i=>(e i).source))
  (f : κ→M×ℝ→ℝ) (P : κ→M→ℝ)

def coordinate (ij : ι×κ) : F×ℝ→ℝ := GG39bProductCoordinates.coordinate (e ij.1) (p.guard ij.1) (f ij.2)
def profile (ij : ι×κ) : F→ℝ := GG39bNativeClosure.coordinate (e ij.1) (fun y=>p.guard ij.1 y*P ij.2 y)
def closure (ij : ι×κ) : Set F := GG39bProductCoordinates.closure (e ij.1) (p.guard ij.1)

variable (hf : ∀j,ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (f j))
  (hP : ∀j,ContMDiff I 𝓘(ℝ) ∞ (P j))
  (he : ∀i,ContMDiffOn 𝓘(ℝ,F) I ∞ (e i).symm (e i).target)
  (ψ : ℝ→ℝ) (hψs : ContDiff ℝ ∞ ψ) (a b l r : ℝ) (hψ : tsupport ψ⊆Icc l r)
  (hlo : ∀i q,q.2≤a→f i q=0) (hhi : ∀i q,b≤q.2→f i q=P i q.1)

include hf he in
theorem coordinate_smooth (ij : ι×κ) : ContDiff ℝ ∞ (coordinate I e p f ij) :=
  GG39bProductCoordinates.coordinate_smooth I _ _ _ (HasCompactSupport.of_compactSpace _)
    (p.guard_support ij.1) (p.guard_smooth ij.1) (hf ij.2) (he ij.1)

include hP he in
theorem profile_smooth (ij : ι×κ) : ContDiff ℝ ∞ (profile I e p P ij) :=
  GG39bFiniteChartFamily.coordinate_smooth e p P hP he ij

theorem profile_compact (ij : ι×κ) : HasCompactSupport (profile I e p P ij) :=
  GG39bFiniteChartFamily.coordinate_compact e p P ij

theorem closure_compact (ij : ι×κ) : IsCompact (closure I e p (κ:=κ) ij) :=
  GG39bProductCoordinates.closure_compact _ _ (HasCompactSupport.of_compactSpace _) (p.guard_support ij.1)

theorem coordinate_spatial (ij : ι×κ) (q : F×ℝ) (hq : coordinate I e p f ij q≠0) :
    q.1∈closure I e p ij :=
  GG39bProductCoordinates.coordinate_spatial_support _ _ _ (p.guard_support ij.1) q hq

include hlo in
theorem coordinate_low (ij : ι×κ) (q : F×ℝ) (hq : q.2≤a) : coordinate I e p f ij q=0 :=
  GG39bProductCoordinates.coordinate_low _ _ _ a (hlo ij.2) q hq
include hhi in
theorem coordinate_high (ij : ι×κ) (q : F×ℝ) (hq : b≤q.2) : coordinate I e p f ij q=profile I e p P ij q.1 :=
  GG39bProductCoordinates.coordinate_high _ _ _ (P ij.2) b (hhi ij.2) q hq

include hf hP he hψs hψ hlo hhi in
theorem exists_bound (m : ℕ) : ∃C : ℝ,0≤C ∧ ∀ij k j,j≤m→∀q,
    ‖iteratedFDeriv ℝ j (GG39bEventuallyProduct.piece (coordinate I e p f ij) ψ k) q‖≤C :=
  GG39bEventuallyProduct.exists_uniform_bound (coordinate I e p f) (profile I e p P) ψ a b l r
    (coordinate_smooth I e p f hf he) (profile_smooth I e p P hP he) hψs hψ
    (profile_compact I e p P) (closure I e p) (closure_compact I e p)
    (coordinate_spatial I e p f) (coordinate_low I e p f a hlo) (coordinate_high I e p f P b hhi) m

def derivativeRange (m : ℕ) : Set ℝ := {v | ∃ij : ι×κ,∃k : ℤ,∃j≤m,∃q : F×ℝ,
  v=‖iteratedFDeriv ℝ j (GG39bEventuallyProduct.piece (coordinate I e p f ij) ψ k) q‖}
def derivativeBound (m : ℕ) : ℝ := max 0 (sSup (derivativeRange I e p f ψ m))+1

theorem derivativeBound_positive (m : ℕ) : 0<derivativeBound I e p f ψ m := by
  unfold derivativeBound
  linarith [le_max_left (0:ℝ) (sSup (derivativeRange I e p f ψ m))]

include hf hP he hψs hψ hlo hhi in
theorem coordinate_bound (m j : ℕ) (hj : j≤m) (ij : ι×κ) (k : ℤ) (q : F×ℝ) :
    ‖iteratedFDeriv ℝ j (GG39bEventuallyProduct.piece (coordinate I e p f ij) ψ k) q‖≤
      derivativeBound I e p f ψ m := by
  obtain ⟨C,hC,hCb⟩ := exists_bound I e p f P hf hP he ψ hψs a b l r hψ hlo hhi m
  have hb : BddAbove (derivativeRange I e p f ψ m) :=
    ⟨C,by rintro v ⟨ij,k,j,hj,q,rfl⟩;exact hCb ij k j hj q⟩
  have h := le_csSup hb (show ‖iteratedFDeriv ℝ j (GG39bEventuallyProduct.piece
    (coordinate I e p f ij) ψ k) q‖∈derivativeRange I e p f ψ m from ⟨ij,k,j,hj,q,rfl⟩)
  unfold derivativeBound
  linarith [le_max_right (0:ℝ) (sSup (derivativeRange I e p f ψ m))]

theorem coordinate_eventuallyEq (i : ι) (j : κ) (q : F×ℝ)
    (hq : q.1∈(e i).target) (hy : (e i).symm q.1∈tsupport (p.scalar i)) :
    coordinate I e p f (i,j)=ᶠ[𝓝 q](fun z=>f j ((e i).symm z.1,z.2)) :=
  GG39bProductCoordinates.coordinate_eventuallyEq _ _ _ q hq
    ((p.guard_one_nhds i).filter_mono (nhds_le_nhdsSet hy))

include hf hP he hψs hψ hlo hhi in
theorem native_bound (m j : ℕ) (hj : j≤m) (i : ι) (v : κ) (k : ℤ) (q : F×ℝ)
    (hq : q.1∈(e i).target) (hy : (e i).symm q.1∈tsupport (p.scalar i)) :
    ‖iteratedFDeriv ℝ j (fun z=>f v ((e i).symm z.1,z.2)*ψ (z.2-k)) q‖≤
      derivativeBound I e p f ψ m := by
  have hh : GG39bEventuallyProduct.piece (coordinate I e p f (i,v)) ψ k=ᶠ[𝓝 q]
      (fun z=>f v ((e i).symm z.1,z.2)*ψ (z.2-k)) := by
    filter_upwards [coordinate_eventuallyEq I e p f i v q hq hy] with z hz
    exact congrArg (fun v=>v*ψ (z.2-k)) hz
  rw [← (hh.iteratedFDeriv ℝ j).eq_of_nhds]
  exact coordinate_bound I e p f P hf hP he ψ hψs a b l r hψ hlo hhi m j hj (i,v) k q

#print axioms native_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bProductFiniteEstimates
