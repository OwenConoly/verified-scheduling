.PHONY: atl codegen all clean

all: atl codegen

codegen: atl
	$(MAKE) -C codegen

atl:
	$(MAKE) -C atl

clean::
	$(MAKE) -C atl clean
	$(MAKE) -C codegen clean
