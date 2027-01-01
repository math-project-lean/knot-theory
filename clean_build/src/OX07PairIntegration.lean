import OX07OriginalReadback
import SC28ComplexPairingCupBoundary

/-! Integration of actual invariant native coefficients on the original
admissible simplex species.  The OX04 input supplies local pullback descent;
the product, Stokes comparison and wedge readback below are proved here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open Set Filter CategoryTheory
open scoped ContDiff Simplicial Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
open SC24 SC20Actual SC22 SC22R1
variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) (I : OX04Input N)

def simplexIntegral (k : ℕ) (s : (nativeSSet N) _⦋k⦌) (a : InvariantForm N k) : ℂ :=
  coefficientIntegral k (pullbackCoefficient N I k k s a)

def integration (k : ℕ) (a : InvariantForm N k) : Cochain (nativeSSet N) k :=
  cochainOfValues (nativeSSet N) k (fun s => simplexIntegral N I k s a)

theorem integration_generator (k : ℕ) (a : InvariantForm N k)
    (s : (nativeSSet N) _⦋k⦌) :
    simplexValue (nativeSSet N) k (integration N I k a) s = simplexIntegral N I k s a :=
  cochainOfValues_generator _ _ _ _

theorem integration_closed (k : ℕ) (a : InvariantForm N k) (ha : Closed N a) :
    cochainD (nativeSSet N) k (integration N I k a) = 0 := by
  apply SC28ComplexPairing.cochain_ext_simplex _ (k+1)
  intro s
  change simplexValue (nativeSSet N) (k+1)
    (((nativeSSet N).chainComplex rationalCoeff).d (k+1) k ≫ integration N I k a) s = 0
  rw [SC28ComplexPairing.simplexValue_boundary]
  have h := closed_simplex_stokes k (pullbackCoefficient N I (k+1) k s a)
    (pullbackCoefficient_smooth N I (k+1) k s a)
    (pullbackCoefficient_closed N I (k+1) k s a ha)
  rw [original_boundaryIntegral_eq] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [integration_generator]
  congr 1
  exact coefficientIntegral_congr k _ _ (pullbackCoefficient_face N I k k i s a)

def topPairCoefficient (m : ℕ) (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (s t : (nativeSSet N) _⦋m⦌) :
    IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin 4]→L[ℝ] ℂ :=
  fun z => topWedge p (pullbackCoefficient N I m p.val s a z)
    (pullbackCoefficient N I m (4-p.val) t b z)

def topPairIntegral (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) (s t : (nativeSSet N) _⦋4⦌) : ℂ :=
  coefficientIntegral 4 (topPairCoefficient N I 4 p a b s t)

theorem topPairCoefficient_smooth (m : ℕ) (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) (s t : (nativeSSet N) _⦋m⦌) :
    ContDiffOn ℝ ∞ (topPairCoefficient N I m p a b s t) (IF01.coordinateSimplex m) :=
  topWedge_smooth p _ _ (pullbackCoefficient_smooth N I m p.val s a)
    (pullbackCoefficient_smooth N I m (4-p.val) t b)

theorem topPairCoefficient_face (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) (s t : (nativeSSet N) _⦋5⦌) (i : Fin 6) :
    EqOn (topPairCoefficient N I 4 p a b
      ((nativeSSet N).map (SimplexCategory.δ i).op s)
      ((nativeSSet N).map (SimplexCategory.δ i).op t))
      (coordinateFacePullback 4 4 i (topPairCoefficient N I 5 p a b s t))
      (IF01.coordinateSimplex 4) := by
  intro z hz
  have ha := pullbackCoefficient_face N I 4 p.val i s a hz
  have hb := pullbackCoefficient_face N I 4 (4-p.val) i t b hz
  exact (congrArg₂ (topWedge p) ha hb).trans (topWedge_comp p _ _ _).symm

theorem topPairIntegral_stokes (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) (ha : Closed N a) (hb : Closed N b)
    (s t : (nativeSSet N) _⦋5⦌) :
    (∑ i : Fin 6, IF03.faceSign i.val • topPairIntegral N I p a b
      ((nativeSSet N).map (SimplexCategory.δ i).op s)
      ((nativeSSet N).map (SimplexCategory.δ i).op t)) = 0 := by
  have hD (z : IF01.Coordinates 5) (hz : z ∈ interior (IF01.coordinateSimplex 5)) :
      extDerivWithin (topPairCoefficient N I 5 p a b s t)
        (interior (IF01.coordinateSimplex 5)) z = 0 :=
    topWedge_closed p _ _ _ z
      ((pullbackCoefficient_smooth N I 5 p.val s a).mono interior_subset)
      ((pullbackCoefficient_smooth N I 5 (4-p.val) t b).mono interior_subset)
      hz (isOpen_interior.uniqueDiffOn z hz)
      (pullbackCoefficient_closed N I 5 p.val s a ha z hz)
      (pullbackCoefficient_closed N I 5 (4-p.val) t b hb z hz)
  have hs := closed_simplex_stokes 4 (topPairCoefficient N I 5 p a b s t)
    (topPairCoefficient_smooth N I 5 p a b s t) hD
  rw [original_boundaryIntegral_eq] at hs
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact coefficientIntegral_congr 4 _ _ (topPairCoefficient_face N I p a b s t i)

theorem topPairIntegral_diagonal (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val)) (s : (nativeSSet N) _⦋4⦌) :
    topPairIntegral N I p a b s s = simplexIntegral N I 4 s (topWedgeForm N p a b) := by
  exact (coefficientIntegral_congr 4 _ _
    (pullbackCoefficient_topWedge N I 4 p s a b)).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
