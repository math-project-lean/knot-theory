import CT06OriginalRelativeCapBridge
import CT06OriginalRelativeCohomology
import CT06OriginalCapAlgebra
import CT06NativeTypeAlignment

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalNativeDuality

open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open CT06NativeCapHomology CT06RelativeCap24Cycle
open CT06OriginalH2Class CT06OriginalCapAlgebra CT06OriginalRelativeCohomology
open CT06OriginalRelativeCochains CT06OriginalRelativeCapBridge

variable (X : Type) [TopologicalSpace X] (A : Set X)
variable (z : Chain 4 X) (hz : SupportedIn 3 A ((integralSingularChains X).d 4 3 z))

/-- The exact original relative fundamental class, with no cycle replacement. -/
def sourceTopClass : Htop ℤ (pair X A) :=
  moduleHomologyClass (SCtop ℤ (pair X A)) (sourceTopRep X A z hz)

/-- D_W is the existing native cap with the literal original relative class. -/
def sourceCapDuality (a : Hco ℤ (pair X A)) : Habs ℤ (pair X A) :=
  capOnHomology ℤ (pair X A) a (sourceTopClass X A z hz)

theorem sourceCapDuality_ofRep (a : CoRep ℤ (pair X A)) :
    sourceCapDuality X A z hz (moduleHomologyClass (SCco ℤ (pair X A)) a) =
      moduleHomologyClass (SCabs ℤ (pair X A))
        (capRep ℤ (pair X A) a (sourceTopRep X A z hz)) :=
  capOnHomology_ofReps ℤ (pair X A) a (sourceTopRep X A z hz)

theorem sourceCapDuality_represents (a : CoRep ℤ (pair X A)) :
    RepresentsH2 (capTwoFour X (integerCochain X A 2 a.val) z)
      (sourceCapDuality X A z hz (moduleHomologyClass (SCco ℤ (pair X A)) a)) :=
  native_cap_represents_original X A a z hz

theorem sourceCapDuality_sub (a b : Hco ℤ (pair X A)) :
    sourceCapDuality X A z hz (a - b) =
      sourceCapDuality X A z hz a - sourceCapDuality X A z hz b := by
  obtain ⟨a', rfl⟩ := moduleHomologyClass_surjective (SCco ℤ (pair X A)) a
  obtain ⟨b', rfl⟩ := moduleHomologyClass_surjective (SCco ℤ (pair X A)) b
  have hrep : capRep ℤ (pair X A) (a' - b') (sourceTopRep X A z hz) =
      capRep ℤ (pair X A) a' (sourceTopRep X A z hz) -
        capRep ℤ (pair X A) b' (sourceTopRep X A z hz) := by
    apply Subtype.ext
    change (capRep ℤ (pair X A) (a' - b') (sourceTopRep X A z hz)).val =
      (capRep ℤ (pair X A) a' (sourceTopRep X A z hz)).val -
        (capRep ℤ (pair X A) b' (sourceTopRep X A z hz)).val
    rw [capRep_val_original, capRep_val_original, capRep_val_original]
    have hd : integerCochain X A 2 (cochainRep ℤ (pair X A) (a' - b')) =
        integerCochain X A 2 a'.val - integerCochain X A 2 b'.val := by
      ext c
      rfl
    rw [hd, originalCap_sub, LinearMap.sub_apply]
  calc
    _ = sourceCapDuality X A z hz
        (moduleHomologyClass (SCco ℤ (pair X A)) (a' - b')) := by rw [map_sub]
    _ = moduleHomologyClass (SCabs ℤ (pair X A))
        (capRep ℤ (pair X A) (a' - b') (sourceTopRep X A z hz)) :=
      sourceCapDuality_ofRep X A z hz (a' - b')
    _ = moduleHomologyClass (SCabs ℤ (pair X A))
          (capRep ℤ (pair X A) a' (sourceTopRep X A z hz)) -
        moduleHomologyClass (SCabs ℤ (pair X A))
          (capRep ℤ (pair X A) b' (sourceTopRep X A z hz)) := by rw [hrep, map_sub]
    _ = _ := by rw [sourceCapDuality_ofRep, sourceCapDuality_ofRep]

theorem sourceCapDuality_zero : sourceCapDuality X A z hz 0 = 0 := by
  have h := sourceCapDuality_sub X A z hz 0 0
  simpa only [sub_self] using h

variable {K : Representative} (d : ImmersedDisk K)
abbrev originalBoundary : Set (GlobalBlowup d) := (𝓡∂ 4).boundary (GlobalBlowup d)
local notation "W" => GlobalBlowup d
local notation "Bdy" => originalBoundary d

/-- The original hQ kernel clause is exactly injectivity of native cap. -/
theorem original_PD_native_kernel (zW : Chain 4 W)
    (hzW : SupportedIn 3 Bdy ((integralSingularChains W).d 4 3 zW))
    (hPD : PoincareDualityCondition d zW) (a : CoRep ℤ (pair W Bdy)) :
    sourceCapDuality W Bdy zW hzW (moduleHomologyClass (SCco ℤ (pair W Bdy)) a) = 0 ↔
      moduleHomologyClass (SCco ℤ (pair W Bdy)) a = 0 := by
  have hφ := sourceCoRep_original_cocycle W Bdy a
  have hr := sourceCapDuality_represents W Bdy zW hzW a
  constructor
  · intro he
    rw [he] at hr
    exact (sourceCoClass_zero_iff_primitive W Bdy a).2 ((hPD.2.2 _ hφ).1 hr)
  · intro he
    have hz0 := (hPD.2.2 _ hφ).2 ((sourceCoClass_zero_iff_primitive W Bdy a).1 he)
    exact original_representsH2_unique _ hr hz0

/-- Native relative integral cap duality follows from the three actual
original hQ clauses. No Poincare duality result is postulated. -/
theorem original_PD_native_bijective (zW : Chain 4 W)
    (hzW : SupportedIn 3 Bdy ((integralSingularChains W).d 4 3 zW))
    (hPD : PoincareDualityCondition d zW) :
    Function.Bijective (sourceCapDuality W Bdy zW hzW) := by
  constructor
  · intro a b he
    obtain ⟨c, hc⟩ := moduleHomologyClass_surjective (SCco ℤ (pair W Bdy)) (a - b)
    have hz0 : sourceCapDuality W Bdy zW hzW
        (moduleHomologyClass (SCco ℤ (pair W Bdy)) c) = 0 := by
      rw [hc, sourceCapDuality_sub, he, sub_self]
    have hzero := (original_PD_native_kernel d zW hzW hPD c).1 hz0
    exact sub_eq_zero.mp (hc.symm.trans hzero)
  · intro h
    obtain ⟨φ, hφ, hrep⟩ := hPD.2.1 h
    let a : CoRep ℤ (pair W Bdy) := sourceCoRep W Bdy φ hφ
    refine ⟨moduleHomologyClass (SCco ℤ (pair W Bdy)) a, ?_⟩
    have hr := sourceCapDuality_represents W Bdy zW hzW a
    have hread : integerCochain W Bdy 2 a.val = φ := sourceCoRep_readback W Bdy φ hφ
    rw [hread] at hr
    exact original_representsH2_unique _ hr hrep

/-- The original hQ evaluates the first slot's actual native cap-dual on the
same original cycle in its second slot. The two ordered slots are retained. -/
theorem original_hQ_native_readback (zW : Chain 4 W)
    (hzW : SupportedIn 3 Bdy ((integralSingularChains W).d 4 3 zW))
    (Q : IntersectionForm d) (hQ : RealizesIntersection d zW Q)
    (a : CoRep ℤ (pair W Bdy)) (c : AbsRep ℤ (pair W Bdy)) :
    Q (sourceCapDuality W Bdy zW hzW (moduleHomologyClass (SCco ℤ (pair W Bdy)) a))
        (moduleHomologyClass (SCabs ℤ (pair W Bdy)) c) =
      integerCochain W Bdy 2 a.val c.val :=
  hQ.2 _ _ _ c.val (sourceCoRep_original_cocycle W Bdy a)
    (sourceCapDuality_represents W Bdy zW hzW a) (original_represents_moduleClass c)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalNativeDuality
