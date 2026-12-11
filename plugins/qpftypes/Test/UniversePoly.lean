import Qpf

universe u

namespace Test

codata UStream (α : Type u) β
  | cons : α → β → UStream α β → UStream α β

/-- info: @UStream.cons : {α β : Type u_1} → α → β → UStream α β → UStream α β -/
#guard_msgs in
  #check @UStream.cons

example : Type 1 := UStream (Type) (Type)

end Test
