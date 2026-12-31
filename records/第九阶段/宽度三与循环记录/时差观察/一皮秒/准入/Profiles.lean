import Contracts

/- Generated verbatim from the reviewed timing constants via profiles.py.
   Only these specific path profiles are covered by the numerical bounds. -/
open Admission
namespace Actual
variable {P J D : Int}

def b0I : Paths := ⟨518, 517, 537, 147, 147, 89, 89, 97, 74, 75, 82, 136⟩
theorem fit_b0I : Fit b0I := by constructor <;> decide
theorem use_b0I (hj : 0 ≤ J) : safe b0I P J ↔ 131 ≤ P ∧ J < P + 94 := by
  rw [safe_iff b0I fit_b0I hj]
  rfl

def b0J : Paths := ⟨517, 518, 537, 147, 147, 89, 89, 97, 75, 74, 82, 136⟩
theorem fit_b0J : Fit b0J := by constructor <;> decide
theorem use_b0J (hj : 0 ≤ J) : safe b0J P J ↔ 131 ≤ P ∧ J < P + 94 := by
  rw [safe_iff b0J fit_b0J hj]
  rfl

def b1I : Paths := ⟨412, 411, 427, 106, 106, 76, 77, 82, 61, 62, 56, 112⟩
theorem fit_b1I : Fit b1I := by constructor <;> decide
theorem use_b1I (hj : 0 ≤ J) : safe b1I P J ↔ 112 ≤ P ∧ J < P + 77 := by
  rw [safe_iff b1I fit_b1I hj]
  rfl

def b1J : Paths := ⟨411, 412, 427, 106, 106, 77, 76, 82, 62, 61, 56, 112⟩
theorem fit_b1J : Fit b1J := by constructor <;> decide
theorem use_b1J (hj : 0 ≤ J) : safe b1J P J ↔ 112 ≤ P ∧ J < P + 77 := by
  rw [safe_iff b1J fit_b1J hj]
  rfl

def b2I : Paths := ⟨215, 215, 217, 54, 55, 42, 43, 46, 32, 33, 29, 62⟩
theorem fit_b2I : Fit b2I := by constructor <;> decide
theorem use_b2I (hj : 0 ≤ J) : safe b2I P J ↔ 70 ≤ P ∧ J < P + 34 := by
  rw [safe_iff b2I fit_b2I hj]
  rfl

def b2J : Paths := ⟨215, 215, 217, 55, 54, 43, 42, 46, 33, 32, 29, 62⟩
theorem fit_b2J : Fit b2J := by constructor <;> decide
theorem use_b2J (hj : 0 ≤ J) : safe b2J P J ↔ 70 ≤ P ∧ J < P + 35 := by
  rw [safe_iff b2J fit_b2J hj]
  rfl

def b3I : Paths := ⟨213, 213, 216, 52, 53, 43, 44, 47, 33, 34, 27, 65⟩
theorem fit_b3I : Fit b3I := by constructor <;> decide
theorem use_b3I (hj : 0 ≤ J) : safe b3I P J ↔ 72 ≤ P ∧ J < P + 36 := by
  rw [safe_iff b3I fit_b3I hj]
  rfl

def b3J : Paths := ⟨213, 213, 216, 53, 52, 44, 43, 47, 34, 33, 27, 65⟩
theorem fit_b3J : Fit b3J := by constructor <;> decide
theorem use_b3J (hj : 0 ≤ J) : safe b3J P J ↔ 72 ≤ P ∧ J < P + 37 := by
  rw [safe_iff b3J fit_b3J hj]
  rfl

def f0I : Paths := ⟨512, 511, 535, 142, 142, 90, 90, 98, 74, 75, 76, 139⟩
theorem fit_f0I : Fit f0I := by constructor <;> decide
def test_f0I (P J D : Int) :=
  allowed f0I P J D (28) (3) ∧ allowed f0I P J D (42) (-13)
theorem use_f0I (hj : 0 ≤ J) (hd : 0 ≤ D) :
    test_f0I P J D ↔
    131 ≤ P ∧ J < P + 98 ∧ D + 42 ≤ min (max 232 (602-J)) 601 := by
  unfold test_f0I
  rw [allowed_iff f0I fit_f0I hj hd (by decide),
      allowed_iff f0I fit_f0I hj hd (by decide)]
  have x : base f0I = 131 := by decide
  have y : gap f0I = 98 := by decide
  have z : earliest f0I J = min (max 232 (602-J)) 601 := by rfl
  rw [x,y,z]
  omega

def f0J : Paths := ⟨511, 512, 535, 142, 142, 90, 90, 98, 75, 74, 76, 139⟩
theorem fit_f0J : Fit f0J := by constructor <;> decide
def test_f0J (P J D : Int) :=
  allowed f0J P J D (28) (3) ∧ allowed f0J P J D (42) (-13)
theorem use_f0J (hj : 0 ≤ J) (hd : 0 ≤ D) :
    test_f0J P J D ↔
    131 ≤ P ∧ J < P + 98 ∧ D + 42 ≤ min (max 232 (601-J)) 602 := by
  unfold test_f0J
  rw [allowed_iff f0J fit_f0J hj hd (by decide),
      allowed_iff f0J fit_f0J hj hd (by decide)]
  have x : base f0J = 131 := by decide
  have y : gap f0J = 98 := by decide
  have z : earliest f0J J = min (max 232 (601-J)) 602 := by rfl
  rw [x,y,z]
  omega

def f1I : Paths := ⟨411, 410, 427, 106, 106, 77, 78, 83, 62, 63, 55, 115⟩
theorem fit_f1I : Fit f1I := by constructor <;> decide
def test_f1I (P J D : Int) :=
  allowed f1I P J D (24) (-5) ∧ allowed f1I P J D (30) (-11)
theorem use_f1I (hj : 0 ≤ J) (hd : 0 ≤ D) :
    test_f1I P J D ↔
    114 ≤ P ∧ J < P + 79 ∧ D + 30 ≤ min (max 183 (488-J)) 488 := by
  unfold test_f1I
  rw [allowed_iff f1I fit_f1I hj hd (by decide),
      allowed_iff f1I fit_f1I hj hd (by decide)]
  have x : base f1I = 114 := by decide
  have y : gap f1I = 79 := by decide
  have z : earliest f1I J = min (max 183 (488-J)) 488 := by rfl
  rw [x,y,z]
  omega

def f1J : Paths := ⟨410, 411, 427, 106, 106, 78, 77, 83, 63, 62, 55, 115⟩
theorem fit_f1J : Fit f1J := by constructor <;> decide
def test_f1J (P J D : Int) :=
  allowed f1J P J D (24) (-5) ∧ allowed f1J P J D (30) (-11)
theorem use_f1J (hj : 0 ≤ J) (hd : 0 ≤ D) :
    test_f1J P J D ↔
    114 ≤ P ∧ J < P + 79 ∧ D + 30 ≤ min (max 184 (488-J)) 488 := by
  unfold test_f1J
  rw [allowed_iff f1J fit_f1J hj hd (by decide),
      allowed_iff f1J fit_f1J hj hd (by decide)]
  have x : base f1J = 114 := by decide
  have y : gap f1J = 79 := by decide
  have z : earliest f1J J = min (max 184 (488-J)) 488 := by rfl
  rw [x,y,z]
  omega

def f2I : Paths := ⟨215, 215, 224, 55, 55, 43, 44, 47, 33, 34, 29, 63⟩
theorem fit_f2I : Fit f2I := by constructor <;> decide
def test_f2I (P J D : Int) :=
  allowed f2I P J D (19) (-10) ∧ allowed f2I P J D (15) (-6)
theorem use_f2I (hj : 0 ≤ J) (hd : 0 ≤ D) :
    test_f2I P J D ↔
    64 ≤ P ∧ J < P + 42 ∧ D + 19 ≤ min (max 98 (258-J)) 259 := by
  unfold test_f2I
  rw [allowed_iff f2I fit_f2I hj hd (by decide),
      allowed_iff f2I fit_f2I hj hd (by decide)]
  have x : base f2I = 64 := by decide
  have y : gap f2I = 42 := by decide
  have z : earliest f2I J = min (max 98 (258-J)) 259 := by rfl
  rw [x,y,z]
  omega

def f2J : Paths := ⟨215, 215, 224, 55, 55, 44, 43, 47, 34, 33, 29, 63⟩
theorem fit_f2J : Fit f2J := by constructor <;> decide
def test_f2J (P J D : Int) :=
  allowed f2J P J D (19) (-10) ∧ allowed f2J P J D (15) (-6)
theorem use_f2J (hj : 0 ≤ J) (hd : 0 ≤ D) :
    test_f2J P J D ↔
    64 ≤ P ∧ J < P + 43 ∧ D + 19 ≤ min (max 99 (259-J)) 258 := by
  unfold test_f2J
  rw [allowed_iff f2J fit_f2J hj hd (by decide),
      allowed_iff f2J fit_f2J hj hd (by decide)]
  have x : base f2J = 64 := by decide
  have y : gap f2J = 43 := by decide
  have z : earliest f2J J = min (max 99 (259-J)) 258 := by rfl
  rw [x,y,z]
  omega

def f3I : Paths := ⟨213, 213, 220, 52, 52, 44, 45, 47, 34, 35, 27, 66⟩
theorem fit_f3I : Fit f3I := by constructor <;> decide
def test_f3I (P J D : Int) :=
  allowed f3I P J D (16) (-8) ∧ allowed f3I P J D (12) (-4)
theorem use_f3I (hj : 0 ≤ J) (hd : 0 ≤ D) :
    test_f3I P J D ↔
    69 ≤ P ∧ J < P + 41 ∧ D + 16 ≤ min (max 96 (257-J)) 258 := by
  unfold test_f3I
  rw [allowed_iff f3I fit_f3I hj hd (by decide),
      allowed_iff f3I fit_f3I hj hd (by decide)]
  have x : base f3I = 69 := by decide
  have y : gap f3I = 41 := by decide
  have z : earliest f3I J = min (max 96 (257-J)) 258 := by rfl
  rw [x,y,z]
  omega

def f3J : Paths := ⟨213, 213, 220, 52, 52, 45, 44, 48, 35, 34, 27, 66⟩
theorem fit_f3J : Fit f3J := by constructor <;> decide
def test_f3J (P J D : Int) :=
  allowed f3J P J D (16) (-8) ∧ allowed f3J P J D (12) (-4)
theorem use_f3J (hj : 0 ≤ J) (hd : 0 ≤ D) :
    test_f3J P J D ↔
    69 ≤ P ∧ J < P + 42 ∧ D + 16 ≤ min (max 97 (258-J)) 257 := by
  unfold test_f3J
  rw [allowed_iff f3J fit_f3J hj hd (by decide),
      allowed_iff f3J fit_f3J hj hd (by decide)]
  have x : base f3J = 69 := by decide
  have y : gap f3J = 42 := by decide
  have z : earliest f3J J = min (max 97 (258-J)) 257 := by rfl
  rw [x,y,z]
  omega

def Closed (P J : Int) : Prop :=
  safe b0I P J ∧
  safe b0J P J ∧
  safe b1I P J ∧
  safe b1J P J ∧
  safe b2I P J ∧
  safe b2J P J ∧
  safe b3I P J ∧
  safe b3J P J

def Pins (P J D : Int) : Prop :=
  test_f0I P J D ∧
  test_f0J P J D ∧
  test_f1I P J D ∧
  test_f1J P J D ∧
  test_f2I P J D ∧
  test_f2J P J D ∧
  test_f3I P J D ∧
  test_f3J P J D

theorem closed_iff (hj : 0 ≤ J) :
    Closed P J ↔ 131 ≤ P ∧ J ≤ P+33 := by
  unfold Closed
  rw [use_b0I hj,
      use_b0J hj,
      use_b1I hj,
      use_b1J hj,
      use_b2I hj,
      use_b2J hj,
      use_b3I hj,
      use_b3J hj]
  omega

theorem pins_iff (hj : 0 ≤ J) (hd : 0 ≤ D) :
    Pins P J D ↔ 131 ≤ P ∧ J ≤ P+40 ∧ D ≤ max 79 (239-J) := by
  unfold Pins
  rw [use_f0I hj hd,
      use_f0J hj hd,
      use_f1I hj hd,
      use_f1J hj hd,
      use_f2I hj hd,
      use_f2J hj hd,
      use_f3I hj hd,
      use_f3J hj hd]
  omega

/-- Pin platform admits one data change; closed platform has stable data.
    Both quantify over all listed profiles and all independent widths. -/
theorem both_iff (hj : 0 ≤ J) (hd : 0 ≤ D) :
    (Pins P J D ∧ Closed P J) ↔ 131 ≤ P ∧ J ≤ P+33 ∧ D ≤ max 79 (239-J) := by
  rw [closed_iff hj,pins_iff hj hd]
  omega

theorem floor_example : Pins 131 164 79 ∧ Closed 131 164 := by
  rw [both_iff (by decide) (by decide)]
  decide

theorem failure_examples :
    ¬ Closed 130 0 ∧ ¬ Closed 131 165 ∧ ¬ Pins 131 164 80 ∧ Pins 131 165 79 := by
  rw [closed_iff (by decide),closed_iff (by decide),
      pins_iff (by decide) (by decide),pins_iff (by decide) (by decide)]
  decide

#print axioms use_f0I
#print axioms use_f0J
#print axioms use_f1I
#print axioms use_f1J
#print axioms use_f2I
#print axioms use_f2J
#print axioms use_f3I
#print axioms use_f3J
#print axioms use_b0I
#print axioms use_b0J
#print axioms use_b1I
#print axioms use_b1J
#print axioms use_b2I
#print axioms use_b2J
#print axioms use_b3I
#print axioms use_b3J
#print axioms closed_iff
#print axioms pins_iff
#print axioms both_iff
#print axioms floor_example
#print axioms failure_examples

end Actual
